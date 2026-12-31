---
name: prove
description: Write a proved version of a function of this project, in Quod.
argument-hint: "[function or file]"
disable-model-invocation: true
---

Make a proved version, in Quod, of the function or file that the user names. Given with the command, if anything: $ARGUMENTS

Follow the skill `quod` of this plugin for the language, the contract and the build. In addition:

1. Read the function, its tests and the places that call it. List what it promises today, and the cases it leaves
   open (empty input, ties, negative numbers, overflow, rounding).
2. If one of these cases changes what the contract says and the code does not settle it, ask the user before you write, as sections 3 and 4 of `intent.md` in the skill `quod` say: two results to choose from.
3. Write the `.quod` file, prove it, and build it to the language of the project, beside the original. Do not replace
   the original nor change its callers yet.
4. Compare the two on the existing tests. A difference is a defect of one of them: show the input.
5. End with the contract in plain words, the differences found, and the question whether to replace the original.
   Give the command that seals the contract: `quod seal FILE`.
