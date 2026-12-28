# Publishes the three packages of the extension on open-vsx.org. A person runs it, with their own token.
#
#   powershell -ExecutionPolicy Bypass -File open-vsx.ps1 VERSION [-Look]     -Look: finds the packages and publishes nothing
#
# The packages are in the zips that the run "VS Code extension" gives on GitHub (Artifacts), downloaded in Downloads.
param([Parameter(Mandatory = $true)][string]$Version, [switch]$Look)
Add-Type -AssemblyName System.IO.Compression.FileSystem
$ErrorActionPreference = 'Stop'
$from = Join-Path $env:USERPROFILE 'Downloads'
$to = Join-Path ([IO.Path]::GetTempPath()) "quodlang-$Version"
New-Item -ItemType Directory -Force $to | Out-Null
$files = @()
foreach ($target in 'win32-x64', 'linux-x64', 'darwin-arm64') {
  $name = "quodlang-$target-$Version.vsix"
  $file = Join-Path $to $name
  $found = $false
  foreach ($zip in Get-ChildItem $from -Filter "quodlang-$target*.zip" | Sort-Object LastWriteTime -Descending) {
    $z = [IO.Compression.ZipFile]::OpenRead($zip.FullName)
    try {
      $e = $z.Entries | Where-Object { $_.Name -eq $name } | Select-Object -First 1
      if ($e) { [IO.Compression.ZipFileExtensions]::ExtractToFile($e, $file, $true); $found = $true }
    } finally { $z.Dispose() }
    if ($found) { break }
  }
  if ($found) { Write-Host "found    $name"; $files += $file } else { Write-Host "MISSING  $name" }
}
if ($files.Count -ne 3) { Write-Host "Nothing is published: download the missing zip in $from first."; exit 1 }
if ($Look) { Write-Host 'The three packages are there. Nothing is published.'; exit 0 }

$env:OVSX_PAT = ([Net.NetworkCredential]::new('', (Read-Host 'Open VSX token (it is not shown)' -AsSecureString)).Password).Trim()
$ErrorActionPreference = 'Continue'
try {
  if (-not $env:OVSX_PAT) { Write-Host 'No token: nothing is published.'; exit 1 }
  $exists = $true
  try { Invoke-RestMethod 'https://open-vsx.org/api/quod-lang' | Out-Null } catch { $exists = $false }
  if (-not $exists) {
    npx.cmd --yes ovsx@1 create-namespace quod-lang
    if ($LASTEXITCODE -ne 0) { Write-Host 'The namespace was not created: nothing is published.'; exit 1 }
  }
  foreach ($file in $files) {
    npx.cmd --yes ovsx@1 publish $file
    if ($LASTEXITCODE -ne 0) { Write-Host "Stopped at $(Split-Path $file -Leaf)."; exit 1 }
  }
  Write-Host 'Published: https://open-vsx.org/extension/quod-lang/quodlang'
} finally { Remove-Item Env:OVSX_PAT -ErrorAction SilentlyContinue }
