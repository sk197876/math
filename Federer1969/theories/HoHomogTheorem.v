(** MK2.tex, Theorem 6.29 [thm:ho] (homog), ll. 2844–2851, and its
    proof, ll. 3052–3105, with Federer (1969), 5.2.15, pp. 554–558:
    the homogeneous estimate for every order q >= 2.

    - [ho_homog_bound_property]: the estimate of order q with a bound
      D(L) E valid whenever alpha_p <= L for 2 <= p <= q + 1.
    - [ho_homog_bound_two]: the case q = 2 ([ho_homog_two]).
    - [ho_homog_bound_step]: the step from q + 2 to q + 3; the sum of
      order q + 2 on the smaller ball B(b, rho_(q+3)) is at most
      D(L) E, and [ho_homog_step_term] bounds the summand of order
      q + 3 with F = max(0, D(L)) E and F_0 = max(0, D(L)).
    - [ho_homog_hypothesis_of_5_2_14]: the assertion of 5.2.14 implies
      [ho_homog_hypothesis] of HoTheorem.v, with
      Delta_0(Lambda_0) = D(Lambda_0).
    - [ho_homog_hypothesis_holds]: for m > 0, with 5.2.14 discharged by
      [federer_5_2_14_holds_proved] (Federer5215Final.v). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP InnerNorm
  InnerMetric HilbertFormCompactness ProductInner RealNormUP NormMetric
  NormRegularity CurrentMapDifferential SymmetricForms
  ContinuousMultilinearSealed CoveringFamilyUP MetricClosedBalls
  FrozenSystemStatements RegularityStatement HoStatement HoQualitative
  HoTheoremArith HoTheoremSkeleton HoTheorem HoHomogBase HoHomogStep
  Federer5215Final.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoHomogTheorem.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation T := (inner_metric_space hX).
Local Notation P := ((X * Y) * H)%type.
Local Notation sum := (@ho_derivative_sum R m k).

(** Source for [ho_homog_bound_property]: MK2 thm:ho (homog),
    ll. 2844–2851: the estimate of order q, with the bound D(L) E for
    every L >= 1 bounding alpha_2, ..., alpha_(q+1); for
    L = Lambda_0 it is the bound Delta_0(Lambda_0) E of (homog). *)
Definition ho_homog_bound_property (c M delta eps : R) (q : nat)
    (Dq : R -> R) :=
  forall (V : set P) (G : P -> R^o) (U : set X) (f : X -> Y)
      (A : X -> S_m H R^o 2) (b : T) (rho : R) (Z : set P)
      (alpha : nat -> R) (E L : R),
    ho_hypotheses c M q V G U f delta A b rho Z alpha ->
    (forall z w : P, V z -> V w -> z.2 = w.2 -> G z = G w) ->
    ho_E U f b rho delta = E%:E ->
    alpha 3%N * E <= eps -> E <= 1 -> 1 <= L ->
    (forall p : nat, (2 <= p <= q.+1)%N -> alpha p <= L) ->
    (sum f b rho (ho_radius rho q) delta q <= (Dq L * E)%:E)%E.

(** Source for [ho_homog_bound_two]: MK2 thm:ho (homog) for q = 2,
    ll. 3052–3070; the bound does not depend on L. *)
Lemma ho_homog_bound_two (c M delta eps0 Gamma0 : R) :
  federer_5_2_14_holds R m k ->
  @federer_5_2_14_conclusion R m k c M delta eps0 Gamma0 ->
  0 < c -> c < M -> 0 < delta -> delta < 1 ->
  exists D2 : R -> R,
    ho_homog_bound_property c M delta (Num.min eps0 (c / 4)) 2 D2.
Proof.
move=> h5214 hcon hc hcM hd0 hd1.
have [C hC] := ho_homog_two h5214 hcon hc hcM hd0 hd1.
exists (fun=> C)=> V G U f A b rho Z alpha E L hyp hcyl hE hsm hE1 _ _.
exact: hC hyp hcyl hE hsm hE1.
Qed.

(** Source for [ho_homog_bound_step]: MK2 thm:ho (homog), proof,
    ll. 3070–3105: the estimate of order q + 2 and the step of order
    q + 3 give the estimate of order q + 3. *)
Lemma ho_homog_bound_step (c M delta eps0 Gamma0 : R) :
  federer_5_2_14_holds R m k ->
  @federer_5_2_14_conclusion R m k c M delta eps0 Gamma0 ->
  0 < c -> c < M -> 0 < delta -> delta < 1 ->
  exists Gam : R, forall (q : nat) (Dq : R -> R),
    ho_homog_bound_property c M delta (Num.min eps0 (c / 4)) q.+2 Dq ->
    ho_homog_bound_property c M delta (Num.min eps0 (c / 4)) q.+3
      (fun L => Num.max 0 (Dq L) + ho_homog_step_constant m k q Gam
        (ho_homog_entry_bound m k q L (Num.max 0 (Dq L))) *
        Num.max 0 (Dq L)).
Proof.
move=> h5214 hcon hc hcM hd0 hd1.
have [Gam [_ hstep]] := ho_homog_step_term h5214 hcon hc hcM hd0 hd1.
exists Gam=> q Dq hD V G U f A b rho Z alpha E L hyp hcyl hE hsm hE1 hL hal.
have [E' [hE' hE0]] := ho_E_finite hd0 hyp.
move: hE'; rewrite hE=> /eqP; rewrite eqe=> /eqP hEE; subst E'.
have hrho : 0 < rho.
  by have [_ [_ [_ [_ [_ [_ [_ [_ [_ [h _]]]]]]]]]] := hyp.
have hyp' := ho_hypotheses_lower (isT : (2 <= q.+2)%N) hyp.
have hal' p : (2 <= p <= q.+3)%N -> alpha p <= L.
  by case/andP=> hp1 hp2; apply: hal; rewrite hp1 (leq_trans hp2).
set Dp := Num.max 0 (Dq L).
have hDp0 : 0 <= Dp by rewrite le_max lexx.
set F := Dp * E.
have hF0 : 0 <= F by rewrite mulr_ge0.
have hFD : F <= Dp by rewrite /F ler_piMr.
have hsum : (sum f b rho (ho_radius rho q.+2) delta q.+2 <= F%:E)%E.
  apply: le_trans (hD V G U f A b rho Z alpha E L hyp' hcyl hE hsm hE1 hL
    hal') _.
  by rewrite lee_fin ler_wpM2r // le_max lexx orbT.
have hterm := hstep q V G U f A b rho Z alpha E F Dp L hyp hcyl hE hsm hF0
  hFD (le_trans ler01 hL) hal hsum.
rewrite ho_derivative_sum_recr.
have hle : (sum f b rho (ho_radius rho q.+3) delta q.+2 <= F%:E)%E.
  apply: le_trans hsum.
  exact: ho_derivative_sum_le (ltW hrho) hd0 (ltW (ho_radius_lt _ hrho)).
apply: le_trans (leeD hle hterm) _.
rewrite -EFinD lee_fin /F le_eqVlt; apply/orP; left; apply/eqP.
by rewrite mulrDl mulrA.
Qed.

(** Source for [ho_homog_bound_all]: MK2 thm:ho (homog), proof,
    ll. 3052–3105: induction on q >= 2. *)
Lemma ho_homog_bound_all (c M delta eps0 Gamma0 : R) :
  federer_5_2_14_holds R m k ->
  @federer_5_2_14_conclusion R m k c M delta eps0 Gamma0 ->
  0 < c -> c < M -> 0 < delta -> delta < 1 ->
  forall q : nat, (2 <= q)%N -> exists Dq : R -> R,
    ho_homog_bound_property c M delta (Num.min eps0 (c / 4)) q Dq.
Proof.
move=> h5214 hcon hc hcM hd0 hd1.
have [Gam hstep] := ho_homog_bound_step h5214 hcon hc hcM hd0 hd1.
case=> [|[|q]] // _; elim: q=> [|q [Dq hDq]].
  exact: ho_homog_bound_two h5214 hcon hc hcM hd0 hd1.
by eexists; exact: hstep q Dq hDq.
Qed.

(** Source for [ho_homog_hypothesis_of_5_2_14]: MK2 thm:ho (homog),
    ll. 2844–2851, and its proof, ll. 3052–3105: assuming the assertion
    of Federer 5.2.14, p. 552, the homogeneous estimate holds for every
    q >= 2 with Delta_0 = D_q and L = Lambda_0. *)
Theorem ho_homog_hypothesis_of_5_2_14 :
  federer_5_2_14_holds R m k -> @ho_homog_hypothesis R m k.
Proof.
move=> h5214 c M delta eps0 Gamma0 hc hcM hd0 hd1 hcon q hq.
have [Dq hDq] := ho_homog_bound_all h5214 hcon hc hcM hd0 hd1 hq.
exists Dq=> V G U f A b rho Z alpha E hyp hcyl hE hsm hE1.
apply: hDq hyp hcyl hE hsm hE1 (ho_lambda_zero_ge1 _ _) _.
by move=> p hp; exact: ho_lambda_zero_alpha.
Qed.

(** Source for [ho_homog_hypothesis_holds]: MK2 thm:ho (homog),
    ll. 2844–2851, and its proof, ll. 3052–3105, with Federer 5.2.14,
    p. 552, proved for m > 0. *)
Theorem ho_homog_hypothesis_holds : (0 < m)%N -> @ho_homog_hypothesis R m k.
Proof.
move=> hm; apply: ho_homog_hypothesis_of_5_2_14.
exact: federer_5_2_14_holds_proved.
Qed.
End HoHomogTheorem.
