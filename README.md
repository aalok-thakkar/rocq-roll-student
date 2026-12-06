# Rocq & Roll: student files

Exercise files for [Rocq & Roll](https://aalok-thakkar.github.io/rocq-roll.html),
an introduction to interactive theorem proving in Rocq. The lecture notes
are at [aalok-thakkar.github.io/rocq-roll.pdf](https://aalok-thakkar.github.io/rocq-roll.pdf).

| File          | Lecture | Topic                                                        |
| ------------- | ------- | ------------------------------------------------------------ |
| `basics.v`    | 1       | Definitions, functions and proofs                            |
| `induction.v` | 2       | Inductive types, recursive functions and proofs by induction |

Each exercise ends in `Admitted`; replace it with your proof. Every file
compiles as it is, so you can step through it before solving anything.

## Run it in the browser

[![Open in GitHub Codespaces](https://github.com/codespaces/badge.svg)](https://codespaces.new/aalok-thakkar/rocq-roll-student?quickstart=1)

This opens VS Code in your browser with Rocq 9.1.1, stdpp 1.13.0 and the
VsRocq extension installed. You need a GitHub account; personal accounts
include a monthly allowance of free Codespaces hours. The first start
takes a minute or two while the prebuilt image is downloaded.

Once it is open, `basics.v` is shown. Use the VsRocq commands (Alt+Down
and Alt+Up step forward and back) and watch the goal panel. `induction.v`
imports `basics.v`: after you change `basics.v`, run `make` in the
terminal before stepping through `induction.v`.

When VsRocq is running, the status bar at the bottom shows
`vsrocq-language-server 2.5.0, rocq 9.1.1`. If it does not appear, or
stepping shows no goals, reload the browser page.

Stop the codespace when you are done (Codespaces menu, bottom left), so
that it does not use up your free hours.

## Run it on your laptop

Install the [Rocq Platform](https://rocq-prover.org/install) with Rocq 9.1
and stdpp 1.13 or later, and VS Code with VsRocq or Emacs with Proof
General. Then, in this folder:

```bash
rocq makefile -f _RocqProject -o Makefile
make
```

Open the folder itself in your editor so that it reads `_RocqProject`.
