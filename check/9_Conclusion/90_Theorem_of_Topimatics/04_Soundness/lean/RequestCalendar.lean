/- Command-line decoder of the request calendar: one canonical decimal natural per line on
standard input, one JSON reply per line on standard output (`Proof.«6_The_C_cycle».«64_Collective_reception».A10_14_RequestCalendar`).
Usage, from the Lean project folder: lake env lean --run <path>/RequestCalendar.lean -/
import Proof.«6_The_C_cycle».«64_Collective_reception».A10_14_RequestCalendar

def main : IO UInt32 := do
  try
    Topimatic.RequestCalendar.run (← IO.getStdin) (← IO.getStdout)
    return 0
  catch err =>
    IO.eprintln s!"requestCalendar: {err}"
    return 1
