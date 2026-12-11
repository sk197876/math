(** Federer (1969), 5.2.15, pp. 554–558, unconditional: the assertion
    of 5.2.14, p. 552, proved in [federer_5_2_14]
    (Federer5214Unconditional.v, for m > 0), discharges the hypothesis
    of [federer_5_2_15_of_5_2_14]. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp.
From Federer Require Import RegularityStatement Federer5214Unconditional
  Federer5215Endpoint.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section Federer5215Final.
Variables (R : realType) (m k : nat).

(** Source for [federer_5_2_14_holds_proved]: Federer 5.2.14, p. 552,
    for every admissible c, M and delta, in the form of
    [federer_5_2_14_holds]. *)
Lemma federer_5_2_14_holds_proved : (0 < m)%N -> federer_5_2_14_holds R m k.
Proof.
move=> hm c M delta hc hcM hd0 hd1.
exact: (@federer_5_2_14 R m k c M delta hm hc hcM hd0 hd1).
Qed.

(** Source for [federer_5_2_15]: Federer 5.2.15, p. 554, with the proof
    of pp. 555–558: under (1)–(6), conclusion (7) and maps Omega_s with
    (8)–(10). *)
Theorem federer_5_2_15 : (0 < m)%N -> federer_5_2_15_statement R m k.
Proof.
move=> hm; apply: federer_5_2_15_of_5_2_14.
exact: federer_5_2_14_holds_proved.
Qed.
End Federer5215Final.
