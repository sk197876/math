(** MK2.tex, Theorem 6.29 [thm:ho], ll. 2750–3105, the local
    quantitative form of Federer (1969), 5.2.15, pp. 554–558, in the
    form [ho_statement] of HoStatement.v:
    - [federer_5_2_15_quantitative_of_5_2_14]: the assertion of 5.2.14
      implies [ho_statement];
    - [federer_5_2_15_quantitative]: [ho_statement] for m > 0, by
      [federer_5_2_14_holds_proved] (Federer5215Final.v). *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp.
From Federer Require Import RegularityStatement HoStatement HoTheorem
  HoStepProof HoHomogTheorem Federer5215Final.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section Federer5215Quantitative.
Variables (R : realType) (m k : nat).

(** Source for [federer_5_2_15_quantitative_of_5_2_14]: MK2 thm:ho,
    ll. 2750–3105, with Federer 5.2.15, pp. 554–558, assuming the
    assertion of Federer 5.2.14, p. 552. *)
Theorem federer_5_2_15_quantitative_of_5_2_14 :
  federer_5_2_14_holds R m k -> ho_statement R m k.
Proof.
move=> h5214; apply: federer_5_2_15_quantitative_of_5_2_14_steps=> //.
  exact: ho_step_hypothesis_of_5_2_14.
exact: ho_homog_hypothesis_of_5_2_14.
Qed.

(** Source for [federer_5_2_15_quantitative]: MK2 thm:ho, ll. 2750–3105,
    with Federer 5.2.14, p. 552, and 5.2.15, pp. 554–558. *)
Theorem federer_5_2_15_quantitative : (0 < m)%N -> ho_statement R m k.
Proof.
move=> hm; apply: federer_5_2_15_quantitative_of_5_2_14.
exact: federer_5_2_14_holds_proved.
Qed.
End Federer5215Quantitative.
