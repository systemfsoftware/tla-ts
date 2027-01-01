# What holds for the search core of the model checker, over every list of reports from a
# fresh start. Frozen: a change here is a change to what the checker promises.

import Base
import ./Core.bend as Core

law handed_numbers_contiguous_from_zero:
  for initial: Nat
  for reports: +List<Core.Report>
  {Core.numbers(Core.handed(Core.start(initial), reports)) == Core.upto(0n, Core.size_total(Core.handed(Core.start(initial), reports))) : +List<Nat>}

law finished_accounts_for_all_found:
  for initial: Nat
  for reports: +List<Core.Report>
  for eq: {Core.finished(Core.run(Core.start(initial), reports)) == True{} : Bool}
  {(Core.size_total(Core.handed(Core.start(initial), reports)), Core.size_total(Core.accepted(Core.start(initial), reports))) == (Core.found(Core.run(Core.start(initial), reports)), Core.found(Core.run(Core.start(initial), reports))) : Nat & Nat}

law found_equals_initial_plus_accepted_fresh:
  for initial: Nat
  for reports: +List<Core.Report>
  {Core.found(Core.run(Core.start(initial), reports)) == (initial + Core.fresh_total(Core.start(initial), reports) : Nat) : Nat}

law no_range_accepted_twice:
  for initial: Nat
  for reports: +List<Core.Report>
  for done: Core.Claim
  for fresh1: Nat
  for fresh2: Nat
  for next: Core.Search
  for eq: {Core.settle(Core.run(Core.start(initial), reports), done, fresh1) == Core.Settled{next} : Core.Settled}
  {Core.settle(next, done, fresh2) == Core.NotOpen{} : Core.Settled}

law refused_ask_changes_nothing:
  for initial: Nat
  for reports: +List<Core.Report>
  for limit: Nat
  for eq: {Core.claim(Core.run(Core.start(initial), reports), limit) == Core.Nothing{} : Core.Claimed}
  {Core.step(Core.run(Core.start(initial), reports), Core.Ask{limit}) == Core.run(Core.start(initial), reports) : Core.Search}

law refused_explored_changes_nothing:
  for initial: Nat
  for reports: +List<Core.Report>
  for done: Core.Claim
  for fresh: Nat
  for eq: {Core.settle(Core.run(Core.start(initial), reports), done, fresh) == Core.NotOpen{} : Core.Settled}
  {Core.step(Core.run(Core.start(initial), reports), Core.Explored{done, fresh}) == Core.run(Core.start(initial), reports) : Core.Search}

law claim_progresses_when_ready_and_nonzero_limit:
  for cursor: Nat
  for ready_pred: Nat
  for open: +List<Core.Claim>
  for limit_pred: Nat
  {Core.claim(Core.Search{cursor, (1n + ready_pred : Nat), open}, (1n + limit_pred : Nat)) != Core.Nothing{} : Core.Claimed}
