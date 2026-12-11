(** MK2.tex, thm:ho, ll. 2750–3105, cf. Federer (1969), 5.2.15,
    pp. 554–557: assembly of the quantitative theorem from 5.2.14.

    - [ho_step_hypothesis]: the inductive step of (est), MK2
      ll. 2961–3051, with eps = min{eps_0, c/4} (MK2 lem:H, l. 2362),
      for every q >= 3.
    - [ho_homog_hypothesis]: the homogeneous case, MK2 ll. 3052–3105,
      for every q >= 2.
    - [federer_5_2_15_quantitative_of_5_2_14_steps]: 5.2.14 together
      with [ho_step_hypothesis] and [ho_homog_hypothesis] implies
      [ho_statement]; the case q = 2 of (est) is [ho_estimate_two]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import FrozenSystemStatements RegularityStatement
  HoStatement HoTheoremSkeleton
  HoTheoremBase.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section HoTheorem.
Variables (R : realType) (m k : nat).

(** Source for [ho_step_hypothesis]: MK2 thm:ho, proof of (est) for
    q >= 3, ll. 2961–3051, cf. Federer 5.2.15, p. 557: the summand of
    order q on B(b, rho_q) is at most C (Lambda (1 + F))^((q+1)^2),
    F bounding the sum of order q - 1 on B(b, rho_(q-1)). *)
Definition ho_step_hypothesis :=
  forall c M delta eps0 Gamma0 : R,
    0 < c -> c < M -> 0 < delta -> delta < 1 ->
    @federer_5_2_14_conclusion R m k c M delta eps0 Gamma0 ->
    forall q : nat, (3 <= q)%N -> exists C : R, 0 <= C /\
      @ho_step_property R m k c M delta (Num.min eps0 (c / 4)) q C.

(** Source for [ho_homog_hypothesis]: MK2 thm:ho (homog),
    ll. 2844–2851, and its proof, ll. 3052–3105. *)
Definition ho_homog_hypothesis :=
  forall c M delta eps0 Gamma0 : R,
    0 < c -> c < M -> 0 < delta -> delta < 1 ->
    @federer_5_2_14_conclusion R m k c M delta eps0 Gamma0 ->
    forall q : nat, (2 <= q)%N -> exists Delta0 : R -> R,
      @ho_homog_property R m k c M delta (Num.min eps0 (c / 4)) q Delta0.

(** Source for [federer_5_2_15_quantitative_of_5_2_14_steps]: MK2
    thm:ho, ll. 2750–3105. Given 0 < c < M and 0 < delta < 1, 5.2.14
    yields eps_0 and Gamma_0; eps = min{eps_0, c/4}; (est) for q = 2
    is [ho_estimate_two], and the induction is
    [ho_statement_of_properties]. *)
Theorem federer_5_2_15_quantitative_of_5_2_14_steps :
  federer_5_2_14_holds R m k -> ho_step_hypothesis ->
  ho_homog_hypothesis -> ho_statement R m k.
Proof.
move=> h5214 hstep hhom; apply: ho_statement_of_properties=> //.
move=> c M delta hc hcM hd0 hd1.
have [eps0 [G0 [heps0 hcon]]] := h5214 c M delta hc (ltW hcM) hd0 hd1.
exists (Num.min eps0 (c / 4)); split.
  by rewrite lt_min heps0 divr_gt0.
split; first exact: ho_estimate_two h5214 hcon hc hcM hd0 hd1.
split; first exact: hstep hcM hd0 hd1 hcon.
exact: hhom hcM hd0 hd1 hcon.
Qed.
End HoTheorem.
