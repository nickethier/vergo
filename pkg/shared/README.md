# Not for use by other modules

The vergo command and the library for model tests both need these packages.
Go does not let a command import the `internal` packages of another module, so
they are not in one. Any release can change or remove them without notice.

Use [mbt](../mbt/), [itf](../itf/), [trace](../trace/), [simnet](../simnet/) and
[simclock](../simclock/) instead.
