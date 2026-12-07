(** * Start: Using Rocq in the Editor *)

(** Read this file before Lecture 1. It covers the editor only: how
    to run Rocq on a file, where its answers appear, and what an
    exercise looks like. The lectures explain the language.

    If the editor asks "Do you trust the authors of the files in this
    folder?", choose "Trust Folder & Continue". Rocq does not run
    until you do, and this file shows as plain text. *)

(* ################################################################# *)
(** * Stepping Through a File *)

(** Rocq reads a file one sentence at a time. A sentence ends with a
    period. Rocq checks the whole file as you type, and the panel on
    the right, "Rocq Goals", shows its state at the cursor. To see
    what Rocq says about a line, click at the end of that line. If a
    sentence has an error, it is underlined in red, and the error
    appears under "Messages" in the panel.

    The arrow buttons at the top right of the editor move the cursor
    one sentence forward (down arrow) or back (up arrow). Hover over a
    button to see its keyboard shortcut.

    Click at the end of the line below. *)

Check true.
(* ==> true : bool *)

(** The panel on the right shows Rocq's answer: [true] has type
    [bool]. The comment after each command in these files shows the
    same answer, so you can read a file without running it. *)

Compute andb true false.
(* ==> false : bool *)

(* ################################################################# *)
(** * A First Proof *)

(** A theorem is stated after [Theorem] and proved between [Proof.]
    and [Qed.]. Click at the end of each line of the proof below in
    turn. After [Proof.], the panel shows the _goal_, the
    statement still to be proved, below a line. Hypotheses, when there
    are any, appear above the line. The tactic [reflexivity] closes a
    goal whose two sides compute to the same value; the lectures
    introduce the other tactics. *)

Theorem one_plus_one : 1 + 1 = 2.
Proof.
  reflexivity.
Qed.

(** After [Qed.] the panel shows no goal: the theorem is proved and
    Rocq has recorded it. *)

(* ################################################################# *)
(** * Exercises *)

(** In the lecture files, each exercise is left open as below. Replace
    the line [(* FILL IN HERE *) Admitted.] with [Proof.], your
    tactics and [Qed.], then step through it. [Admitted] tells Rocq to
    accept the statement without a proof, so every file runs to the
    end before you have solved anything.

    Try it here: prove [two_plus_two] the same way as [one_plus_one]. *)

Theorem two_plus_two : 2 + 2 = 4.
(* FILL IN HERE *) Admitted.

(* ################################################################# *)
(** * Files That Use Other Files *)

(** Some files use the definitions of another: [induction.v] uses
    those of [formulas.v], and the Lecture 4 file those of Lecture 3.
    Rocq reads the earlier file from a compiled copy. When the codespace starts, every file is compiled once. If
    you change an earlier file, compile again before you step through
    a later one: open a terminal (menu, then Terminal, then New
    Terminal) and type [make].

    Your changes are saved automatically. When you finish, stop the
    codespace from the "Codespaces" button at the bottom left. *)
