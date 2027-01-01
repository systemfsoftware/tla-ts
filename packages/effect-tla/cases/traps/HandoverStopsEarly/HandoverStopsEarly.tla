---- MODULE HandoverStopsEarly ----
EXTENDS Naturals, FiniteSets
CONSTANTS Jobs, Early
VARIABLES old, new, sent, got
vars == <<old, new, sent, got>>
Init == old = "live" /\ new = "starting" /\ sent = {} /\ got = {}
Start == new = "starting" /\ new' = "live" /\ UNCHANGED <<old, sent, got>>
Stop == /\ old = "live"
        /\ Early \/ new = "live"
        /\ old' = "stopped"
        /\ UNCHANGED <<new, sent, got>>
Send == \E j \in Jobs \ sent :
          /\ sent' = sent \cup {j}
          /\ got' = IF old = "live" \/ new = "live" THEN got \cup {j} ELSE got
          /\ UNCHANGED <<old, new>>
Done == old = "stopped" /\ new = "live" /\ sent = Jobs /\ UNCHANGED vars
Next == Start \/ Stop \/ Send \/ Done
NothingLost == got = sent
OnlyForward == [][old = "stopped" => old' = "stopped"]_vars
====
