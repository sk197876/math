(** Allard (1972), 2.8(3), printed p. 427; blueprint rem:2.8(3). Let U be a
    subset of R^n and mu a measure on U, a function on subsets of the
    metric space metric_subset U as in AllardRectifiabilityPreliminaries.v.
    Regarded as a measure over R^n vanishing on R^n ~ U, mu is the image
    measure of Federer 2.1.2, p. 54, under the inclusion of U in R^n
    ([measure_pushforward]). The remark asserts:
    - Θ^k(ν, a) = 0 if and only if Θ^{*k}(ν, a) = 0; this is Federer's
      [metric_density_zero_iff_upper_zero] and is not restated here;
    - Tan(S, a) = Tan(S ∪ (R^n ~ U), a) for a ∈ U when U is open
      ([allard_tangent_cone_outside]);
    - Allard's Tan^k(mu, a) coincides with Federer's Tan^k(mu, a) of 3.2.16,
      p. 252, for mu extended by zero ([allard_rem_2_8_3_tangent]);
    - Θ^{*k}(mu ⌞ {a + t v : 0 < t < ∞, v ∈ C}, a) = 0 whenever C is a
      compact subset of R^n ~ Tan^k(mu, a) ([allard_rem_2_8_3_compact]);
    - Tan^k(mu, a) ⊆ Tan^k(nu, a) whenever mu ≤ nu
      ([allard_rem_2_8_3_mono]).
    The densities of mu on U and of its extension agree at every radius,
    because the closed balls of metric_subset U are the traces of the
    closed balls of R^n ([allard_restricted_density_transfer]). The
    identification therefore needs neither openness of U nor the second
    assertion. The identification of a k dimensional Tan^k(mu, a) with its
    orthogonal projection is the convention of AllardRectifiableVarifolds.v
    ([approximate_tangent_plane]) and needs no proof. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  PartialFunctionUP MeasureUP MeasureRestriction MeasurePushforward
  MetricSubsetBackground MetricClosedBalls MetricDensities MetricDensityZero
  MetricDensityMonotonicity MetricDensityNumericalBounds TangentConeUP
  MeasureApproximateTangentUP CompactNontangentDirections.
From Allard Require Import AllardRectifiabilityPreliminaries.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TangentCones.
Variable R : realType.
Variables n k : nat.
Local Notation Rn := (R_n R n).
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation RnM := (inner_metric_space hBn).
Local Notation N := (inner_norm hBn).
Local Notation NX := (inner_norm_real_norm hBn).

(** Source for [allard_norm_tangent_cone_subset]: Federer 3.1.21, p. 233:
    Tan(S, a) ⊆ Tan(T, a) whenever S ⊆ T. Supporting lemma. *)
Lemma allard_norm_tangent_cone_subset (S T : set Rn) (a : Rn) :
  S `<=` T -> norm_tangent_cone N S a `<=` norm_tangent_cone N T a.
Proof.
move=> hST v hv e he; have [x [r [hx hr]]] := hv e he.
by exists x, r; split=> //; exact: hST.
Qed.

(** Source for [allard_tangent_cone_outside]: Allard 2.8(3), p. 427:
    Tan(S, a) = Tan(S ∪ (R^n ~ U), a) for a ∈ U, U open. Points of
    R^n ~ U keep a positive distance from a. Direct formalisation. *)
Lemma allard_tangent_cone_outside (U S : set RnM) (a : RnM) :
  open U -> U a ->
  norm_tangent_cone N (S `|` ~` U) a = norm_tangent_cone N S a.
Proof.
move=> hU hUa; apply/seteqP; split; last first.
  by apply: allard_norm_tangent_cone_subset=> x hx; left.
move=> v hv e he.
have /nbhs_ballP [d hd hball] := hU a hUa.
have hm : 0 < Order.min e d by rewrite lt_min he hd.
have [x [r [hx [hr [hxa hxv]]]]] := hv _ hm.
have hme : Order.min e d <= e by rewrite ge_min lexx.
exists x, r; split; last by split=> //; split; exact: lt_le_trans hme.
case: hx=> // hx; exfalso; apply: hx; apply: hball.
rewrite ballEmdist /= metric_sym inner_metric_distanceE.
by apply: lt_le_trans hxa _; rewrite ge_min lexx orbT.
Qed.

Section Transfer.
Variable U : set RnM.
Local Notation Y := (metric_subset U).
Local Notation iota := (fun y : Y => (val y : RnM)).

(** Source for [allard_subset_closed_ball]: Federer 2.2.10, p. 65: the
    closed balls of metric_subset U are the traces on U of the closed balls
    of R^n. Supporting lemma. *)
Lemma allard_subset_closed_ball (a : Y) (r : R) :
  metric_closed_ball a r = iota @^-1` metric_closed_ball (iota a) r.
Proof. by apply/seteqP; split=> y; rewrite /metric_closed_ball /=. Qed.

(** Source for [allard_subset_preimage_complement]: for S ⊆ R^n, the
    points of U outside S form the trace of R^n ~ S on U. Supporting
    lemma. *)
Lemma allard_subset_preimage_complement (S : set RnM) :
  iota @^-1` (U `\` S) = iota @^-1` (~` S).
Proof.
apply/seteqP; split=> y /=; first by move=> [].
by move=> hn; split=> //; exact: set_valP y.
Qed.

(** Source for [allard_restricted_ball_density_transfer]: Allard 2.8(3),
    p. 427: the ball quotients of Federer 2.10.19, p. 181, of
    mu ⌞ (U ∩ T) on U and of the extended measure ⌞ T over R^n agree at
    every radius. Supporting lemma. *)
Lemma allard_restricted_ball_density_transfer (mu : set Y -> \bar R)
    (T : set RnM) (a : Y) :
  metric_ball_density k (measure_restrict mu (iota @^-1` T)) a =
  @metric_ball_density R RnM k
    (measure_restrict (measure_pushforward iota mu) T) (iota a).
Proof.
apply/funext=> r; rewrite /metric_ball_density /measure_restrict
  /measure_pushforward.
by rewrite allard_subset_closed_ball preimage_setI.
Qed.

(** Source for [allard_restricted_density_transfer]: Allard 2.8(3),
    p. 427: the densities of mu ⌞ (U ∩ T) on U and of the extended
    measure ⌞ T over R^n agree. Supporting lemma. *)
Lemma allard_restricted_density_transfer (mu : set Y -> \bar R)
    (T : set RnM) (a : Y) y :
  partial_function_graph (metric_density k
    (measure_restrict mu (iota @^-1` T))) a y <->
  partial_function_graph (@metric_density R RnM k
    (measure_restrict (measure_pushforward iota mu) T)) (iota a) y.
Proof.
rewrite !metric_density_graph /upper_metric_density /lower_metric_density.
by rewrite allard_restricted_ball_density_transfer.
Qed.

(** Source for [allard_rem_2_8_3_tangent]: Allard 2.8(3), p. 427: the cone
    Tan^k(mu, a) of 2.8(1) coincides with Federer's Tan^k(mu, a) of 3.2.16,
    p. 252, mu regarded as a measure over R^n vanishing on R^n ~ U. Given
    S ⊆ R^n, the set S ∩ U ⊆ U has the same trace complement in U, and
    Tan(S ∩ U, a) ⊆ Tan(S, a). Direct formalisation. *)
Theorem allard_rem_2_8_3_tangent (mu : set Y -> \bar R) (a : Y) :
  allard_approximate_tangent_cone k mu a =
  measure_approximate_tangent_cone NX (measure_pushforward iota mu) k (iota a).
Proof.
apply/seteqP; split=> v hv S hS.
- apply: (@allard_norm_tangent_cone_subset (S `&` U)); first by move=> x [].
  apply: hv; first by move=> x [].
  have -> : iota @^-1` (U `\` (S `&` U)) = iota @^-1` (~` S).
    apply/seteqP; split=> y /=.
    + by move=> [_ hn] hy; apply: hn; split=> //; exact: set_valP y.
    + by move=> hn; split; [exact: set_valP y | move=> [hy _]; exact: hn hy].
  exact: (allard_restricted_density_transfer mu (~` S) a 0).2 hS.
- move=> hd; have hS' : partial_function_graph (metric_density k
      (measure_restrict mu (iota @^-1` (U `\` S)))) a 0%E by exact hd.
  rewrite allard_subset_preimage_complement in hS'.
  exact: (hv S ((allard_restricted_density_transfer mu (~` S) a 0).1 hS')).
Qed.

(** Source for [allard_rem_2_8_3_compact]: Allard 2.8(3), p. 427, "We use
    from 3.2.16 that": Θ^{*k}(mu ⌞ {a + t v : 0 < t < ∞, v ∈ C}, a) = 0
    whenever C is a compact subset of R^n ~ Tan^k(mu, a). The proof
    transfers Federer's [compact_nontangent_direction_hull_zero_density]
    through [allard_rem_2_8_3_tangent]. Direct formalisation. *)
Theorem allard_rem_2_8_3_compact (mu : set Y -> \bar R) (a : Y)
    (C : set RnM) :
  is_measure mu -> compact C ->
  (forall v, C v -> ~ allard_approximate_tangent_cone k mu a v) ->
  upper_metric_density k (measure_restrict mu
    (iota @^-1` positive_directional_hull (iota a) C)) a = 0%E.
Proof.
move=> hm hC hout.
have hpf := measure_pushforward_is_measure iota hm.
have hout' v : C v -> ~ measure_approximate_tangent_cone NX
    (measure_pushforward iota mu) k (iota a) v.
  by rewrite -allard_rem_2_8_3_tangent; exact: hout.
have h := @compact_nontangent_direction_hull_zero_density R Rn N NX
  (measure_pushforward iota mu) k (iota a) C hpf hC hout'.
have h' := (allard_restricted_density_transfer mu
  (positive_directional_hull (iota a) C) a 0).2 h.
by have [] := (metric_density_graph _ _ _ _).1 h'.
Qed.

(** Source for [allard_rem_2_8_3_mono]: Allard 2.8(3), p. 427: if mu ≤ nu,
    then Tan^k(mu, a) ⊆ Tan^k(nu, a), because the family of sets S in the
    definition is larger for mu. Direct formalisation. *)
Theorem allard_rem_2_8_3_mono (mu nu : set Y -> \bar R) (a : Y) :
  is_measure mu -> (forall A, (mu A <= nu A)%E) ->
  allard_approximate_tangent_cone k mu a `<=`
    allard_approximate_tangent_cone k nu a.
Proof.
move=> hm hle v hv S hS hnu; apply: hv=> //.
set A := iota @^-1` (U `\` S).
have hmA := measure_restrict_is_measure hm A.
apply/(@metric_density_zero_iff_upper_zero R Y k _ a hmA).
have [_ hup] := @metric_densities_monotone R Y k (measure_restrict mu A)
  (measure_restrict nu A) a (fun B => hle (A `&` B)).
have [hnu0 _] := (metric_density_graph _ _ _ _).1 hnu.
have [_ hge] := @metric_densities_nonnegative R Y k _ a hmA.
by apply/eqP; rewrite eq_le hge andbT -hnu0.
Qed.
End Transfer.
End TangentCones.
