using Avalonia;
using Avalonia.Controls.ApplicationLifetimes;
using Avalonia.Headless;
using Avalonia.Input;
using Avalonia.Themes.Fluent;
using Avalonia.Threading;
using Quod.Generated;

// dotnet run --project cs                          the game
// dotnet run --project cs -- --replay games.txt    the screens of recorded games, to compare with the other languages
// dotnet run --project cs -- --test games.txt      the same games on the keyboard of a real window, without a screen
switch (args)
{
    case ["--replay", var file]: return Replay.Print(file);
    case ["--test", var file]:
        AppBuilder.Configure<App>().UseHeadless(new AvaloniaHeadlessPlatformOptions()).SetupWithoutStarting();
        return Replay.Test(file);
    default: return AppBuilder.Configure<App>().UsePlatformDetect().StartWithClassicDesktopLifetime(args);
}

public sealed class App : Application
{
    private DispatcherTimer? clock;

    public override void Initialize() => Styles.Add(new FluentTheme());

    public override void OnFrameworkInitializationCompleted()
    {
        if (ApplicationLifetime is IClassicDesktopStyleApplicationLifetime desktop)
        {
            var w = new TetrisWindow(DateTime.UtcNow.Ticks % 2147483648, Play);
            desktop.MainWindow = w;
            // before the other windows when it opens, then an ordinary one
            w.Topmost = true;
            w.Opened += (_, _) => DispatcherTimer.RunOnce(() => w.Topmost = false, TimeSpan.FromSeconds(1));
            clock = new DispatcherTimer(TimeSpan.FromMilliseconds(400), DispatcherPriority.Normal, (_, _) => w.On(new Tetris.Event.Down()));
            clock.Start();
        }
        base.OnFrameworkInitializationCompleted();
    }

    // Tones exist on Windows only; the game is silent elsewhere
    private static void Play(Tetris.Sound sound)
    {
        (int, int)[] tones = sound switch
        {
            Tetris.Sound.Line => [(800, 100)],
            Tetris.Sound.End => [(150, 500)],
            Tetris.Sound.Begin => [(440, 100), (660, 150)],
            _ => [],
        };
        if (tones.Length > 0 && OperatingSystem.IsWindows())
            Task.Run(() => { foreach (var (f, ms) in tones) if (OperatingSystem.IsWindows()) Console.Beep(f, ms); });
    }
}

internal static class Replay
{
    private static readonly Dictionary<char, (Tetris.Event Event, PhysicalKey Key)> Keys = new()
    {
        ['L'] = (new Tetris.Event.Left(), PhysicalKey.ArrowLeft), ['R'] = (new Tetris.Event.Right(), PhysicalKey.ArrowRight),
        ['T'] = (new Tetris.Event.Turn(), PhysicalKey.ArrowUp), ['D'] = (new Tetris.Event.Down(), PhysicalKey.ArrowDown),
        ['S'] = (new Tetris.Event.Drop(), PhysicalKey.Space), ['P'] = (new Tetris.Event.Pause(), PhysicalKey.P),
        ['N'] = (new Tetris.Event.Restart(), PhysicalKey.R),
    };

    private static IEnumerable<(long Seed, string Keys)> Games(string file) =>
        File.ReadLines(file).Select(l => l.Split(' ')).Select(p => (long.Parse(p[0]), p[1]));

    public static int Print(string file)
    {
        using var o = new StreamWriter(Console.OpenStandardOutput()) { NewLine = "\n" };
        foreach (var (seed, keys) in Games(file))
        {
            var g = Tetris.Begin(seed);
            foreach (var k in keys)
            {
                var step = Tetris.StepOf(g, Keys[k].Event);
                g = step.Game;
                var s = Tetris.View(g);
                var n = new[] { s.Next.A, s.Next.B, s.Next.C, s.Next.D };
                o.WriteLine(string.Join("", s.Rows.SelectMany(r => r).Select(c => (char)('a' + c))) + "|" + string.Join("", n.Select(c => $"{c.X}{c.Y}"))
                            + $"|{s.NextColour}|{s.Score}|{s.Title}|{s.Hint}|{step.Sound.GetType().Name}");
            }
        }
        return 0;
    }

    public static int Test(string file)
    {
        var (screens, clock) = (0, System.Diagnostics.Stopwatch.StartNew());
        foreach (var (seed, keys) in Games(file))
        {
            if (clock.Elapsed.TotalSeconds > 40) break;
            var w = new TetrisWindow(seed, _ => { });
            var g = Tetris.Begin(seed);
            w.Show();
            foreach (var k in keys)
            {
                w.KeyPressQwerty(Keys[k].Key, RawInputModifiers.None);
                w.KeyReleaseQwerty(Keys[k].Key, RawInputModifiers.None);
                g = Tetris.StepOf(g, Keys[k].Event).Game;
                var s = Tetris.View(g);
                var same = w.Score.Text == s.Score && w.Over.Text == s.Title && w.Hint.Text == s.Hint && w.Next.All(r => r.Fill == TetrisWindow.Colours[s.NextColour]);
                for (var y = 0; y < 20; y++)
                    for (var x = 0; x < 10; x++)
                        same &= w.Cells[y][x].Fill == TetrisWindow.Colours[s.Rows[y][x]];
                if (!same) { Console.WriteLine($"DIFFERENT: seed {seed}, screen {screens}"); return 1; }
                screens++;
            }
            w.Close();
        }
        Console.WriteLine($"Avalonia: {screens} screens, each one what View says");
        return screens > 0 ? 0 : 1;
    }
}
