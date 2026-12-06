# Rocq & Roll: student files

Exercise files for [Rocq & Roll](https://aalok-thakkar.github.io/rocq-roll.html),
an introduction to interactive theorem proving in Rocq. The lecture notes
are at [aalok-thakkar.github.io/rocq-roll.pdf](https://aalok-thakkar.github.io/rocq-roll.pdf).

| Folder      | File          | Topic                                                        |
| ----------- | ------------- | ------------------------------------------------------------ |
| `Basics`    | `start.v`     | Using Rocq in the editor; read this first                    |
| `Lecture-1` | `basics.v`    | Definitions, functions and proofs                            |
| `Lecture-2` | `induction.v` | Inductive types, recursive functions and proofs by induction |
| `Lecture-3` | `stlc.v`      | The simply typed lambda calculus                             |
| `Lecture-4` | `safety.v`    | Progress, preservation and type safety                       |

Each exercise ends in `Admitted`; replace it with your proof. Every file
compiles as it is, so you can step through it before solving anything.

## Run it in the browser

[![Open in GitHub Codespaces](https://github.com/codespaces/badge.svg)](https://codespaces.new/aalok-thakkar/rocq-roll-student?quickstart=1)

This opens VS Code in your browser with Rocq 9.1.1, stdpp 1.13.0 and the
VsRocq extension installed. You need a GitHub account; personal accounts
include a monthly allowance of free Codespaces hours. Opening takes a
few minutes the first time.

VS Code then asks "Do you trust the authors of the files in this
folder?". Choose **Trust Folder & Continue**; Rocq does not run until you
do. If you miss the question, click **Restricted Mode** in the status bar
at the bottom and choose Trust.

When it is ready, `Basics/start.v` is shown. Click at the end of a line
inside a proof: the **Rocq Goals** panel on the right shows the goal at
that point. `start.v` explains the rest. The file list shows only
`Basics`, the lecture folders and this README; compiled files and
setup files are hidden.

When VsRocq is running, the status bar at the bottom shows
`vsrocq-language-server 2.5.0, rocq 9.1.1`. If it does not appear after
a few minutes, or stepping shows no goals, reload the browser page.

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

Open this folder (not a lecture folder) in your editor so that it reads
`_RocqProject`.
