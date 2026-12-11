(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.2 (mr:push) and 3.4 (mr:push:measure): the functions

      f_j(y) = min {1, max {0, j - |y|}}                for y ∈ R^d,
      φ_j(y) = min {f_j(y), j dist(y, R^d ∖ V)}        for y ∈ R^d,

    for j ∈ ℕ and an open set V ⊆ R^d, with dist(y, ∅) = ∞. The
    functions f_j belong to K(R^d)^+, satisfy f_j <= f_{j+1} <= 1 and
    f_j(y) = 1 whenever |y| <= j - 1; the functions φ_j belong to
    K(R^d)^+ and increase to the characteristic function of V. The
    distance to a nonempty set is that of Federer 2.2.10, p. 66
    ([MetricSetDistance.value]); compactness of closed balls is Federer
    1.7.1, p. 28. The index j = 0 gives f_0 = φ_0 = 0. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealNormUP NormMetric NormMetricContinuity
  NormMetricScaleContinuity RealMetricBackground GrassmannAbbreviations
  EuclideanInnerProduct FiniteCoordinates InnerNorm InnerNormInequalities
  InnerMetric InnerBoundedness InnerFiniteCompactness HilbertFormCompactness
  InnerNormDifferential
  EuclideanClosedSupportTubeNorm FunctionLatticeUP CompactSupportFunctionUP
  ExtendedRealOrderLimit MetricSetDistanceUP MetricSetDistanceSealed
  MetricSetDistanceBasic MetricSetDistanceClosure MetricSetDistanceContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [hsys_eventually_limit]: Federer 2.1.1, p. 51: a sequence
    of reals that is eventually equal to l has the limit l. *)
Lemma hsys_eventually_limit (R : realType) (s : nat -> R) (l : R) :
  (exists k, forall j, (k <= j)%N -> s j = l) ->
  extended_order_limit (fun j => (s j)%:E) l%:E.
Proof.
move=> [k hk]; split=> [a ha|b hb]; exists k => j hj; by rewrite hk.
Qed.

(** Source for [hsys_ereal_limit_le]: Federer 2.1.1, p. 51: if every term of
    a sequence in the extended real numbers is at most b, so is its
    limit. *)
Lemma hsys_ereal_limit_le (R : realType) (s : nat -> \bar R) (l b : \bar R) :
  extended_order_limit s l -> (forall j, (s j <= b)%E) -> (l <= b)%E.
Proof.
move=> [hl _] hb; rewrite leNgt; apply/negP => hlt.
have [k hk] := hl b hlt.
by have := hk k (leqnn k); rewrite ltNge hb.
Qed.

(** Source for [hsys_min_dist]: |min {a, b} - min {a', b'}| <=
    |a - a'| + |b - b'| for real numbers a, b, a', b'. *)
Lemma hsys_min_dist (R : realType) (a b a' b' : R) :
  `|Num.min a b - Num.min a' b'| <= `|a - a'| + `|b - b'|.
Proof.
have h1 := ler_norm (a - a'); have h2 := ler_norm (b - b').
have h3 : - (a - a') <= `|a - a'| by rewrite -normrN; exact: ler_norm.
have h4 : - (b - b') <= `|b - b'| by rewrite -normrN; exact: ler_norm.
rewrite ler_norml.
by case: (leP a b) => hab; case: (leP a' b') => hab'; apply/andP; split; lra.
Qed.

(** Source for [hsys_max_dist]: |max {c, a} - max {c, a'}| <= |a - a'|
    for real numbers a, a', c. *)
Lemma hsys_max_dist (R : realType) (c a a' : R) :
  `|Num.max c a - Num.max c a'| <= `|a - a'|.
Proof.
have h1 := ler_norm (a - a').
have h3 : - (a - a') <= `|a - a'| by rewrite -normrN; exact: ler_norm.
rewrite ler_norml.
by case: (leP c a) => ha; case: (leP c a') => ha'; apply/andP; split; lra.
Qed.

(** Source for [hsys_min_le2]: min {a, b} <= min {a', b'} whenever
    a <= a' and b <= b'. *)
Lemma hsys_min_le2 (R : realType) (a b a' b' : R) :
  a <= a' -> b <= b' -> Num.min a b <= Num.min a' b'.
Proof.
by move=> h1 h2; case: (leP a b) => h3; case: (leP a' b') => h4; lra.
Qed.

Section Cutoffs.
Variables (R : realType) (d : nat).
Local Notation X := (R_n R d).
Local Notation hB := (@euclidean_inner_productP R d).
Local Notation N := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation NT := (real_norm_metric_space hN).
Local Notation K := (@compactly_supported_continuous_functions R NT).
Local Notation KP := (positive_function_lattice K).

(** Source for [hsys_cut]: Kolasiński (2026), 3.2,
    f_j(y) = min {1, max {0, j - |y|}} for y ∈ R^d. *)
Definition hsys_cut (j : nat) (y : X) : R :=
  Num.min 1 (Num.max 0 (j%:R - N y)).

(** Source for [hsys_cut_ge0]: Kolasiński (2026), 3.2: 0 <= f_j. *)
Lemma hsys_cut_ge0 j y : 0 <= hsys_cut j y.
Proof.
rewrite /hsys_cut; case: (leP 1 (Num.max 0 (j%:R - N y))) => _ //.
by rewrite le_max lexx.
Qed.

(** Source for [hsys_cut_le1]: Kolasiński (2026), 3.2: f_j <= 1. *)
Lemma hsys_cut_le1 j y : hsys_cut j y <= 1.
Proof. by rewrite /hsys_cut ge_min lexx. Qed.

(** Source for [hsys_cut_mono]: Kolasiński (2026), 3.2:
    f_j <= f_{j+1}. *)
Lemma hsys_cut_mono j y : hsys_cut j y <= hsys_cut j.+1 y.
Proof.
have hj : j%:R - N y <= j.+1%:R - N y :> R by rewrite lerD2r ler_nat.
rewrite /hsys_cut le_min ge_min lexx /= ge_min; apply/orP; right.
by rewrite ge_max le_max lexx /= le_max hj orbT.
Qed.

(** Source for [hsys_cut_one]: Kolasiński (2026), 3.2: f_j(y) = 1
    whenever |y| <= j - 1. *)
Lemma hsys_cut_one j y : N y <= j%:R - 1 -> hsys_cut j y = 1.
Proof.
move=> hy; rewrite /hsys_cut; apply/min_idPl.
by rewrite le_max; apply/orP; right; lra.
Qed.

(** Source for [hsys_cut_zero]: Kolasiński (2026), 3.2: f_j(y) = 0
    whenever j <= |y|. *)
Lemma hsys_cut_zero j y : j%:R <= N y -> hsys_cut j y = 0.
Proof.
move=> hy; rewrite /hsys_cut; have -> : Num.max 0 (j%:R - N y) = 0.
  by apply/max_idPl; lra.
by apply/min_idPr; exact: ler01.
Qed.

(** Source for [hsys_cut_lipschitz]: |f_j(y) - f_j(z)| <= |y - z|. *)
Lemma hsys_cut_lipschitz j y z : `|hsys_cut j y - hsys_cut j z| <= N (y - z).
Proof.
apply: le_trans (hsys_min_dist _ _ _ _) _; rewrite subrr normr0 add0r.
apply: le_trans (hsys_max_dist _ _ _) _.
rewrite opprB addrC addrA subrK distrC.
exact: inner_norm_reverse_triangle.
Qed.

(** Source for [hsys_lipschitz_continuous]: a Lipschitzian map
    R^d → R is continuous (Federer 2.10.43). *)
Lemma hsys_lipschitz_continuous (f : X -> R) (L : R) : 0 <= L ->
  (forall y z, `|f y - f z| <= L * N (y - z)) ->
  continuous (f : NT -> real_line_metric R).
Proof.
move=> hL hf; apply: (metric_fixed_lipschitz_continuous hL) => y z.
by rewrite real_line_metric_distanceE real_norm_metric_distanceE; exact: hf.
Qed.

(** Source for [hsys_ball_compact]: Federer 1.7.1, p. 28: the closed
    ball {y : |y| <= r} of R^d is compact. *)
Lemma hsys_ball_compact (r : R) : compact [set y : NT | N y <= r].
Proof.
apply/(inner_norm_compact_topology_iff hB).
have hc := inner_finite_basis_boundedly_compact (@coordinate_basisP R d).
apply: hc; first exact: inner_norm_sublevel_closed.
by exists r.
Qed.

(** Source for [hsys_vanishing_compact]: Federer 2.5.13, p. 106: a
    continuous function vanishing outside a closed ball has compact
    support. *)
Lemma hsys_vanishing_compact (f : X -> R) (r : R) :
  continuous (f : NT -> real_line_metric R) ->
  (forall y, r < N y -> f y = 0) -> K f.
Proof.
move=> hf h0; split; first exact: hf.
apply: (subclosed_compact _ (hsys_ball_compact (r := r))).
  exact: closed_closure.
have hc : closed [set y : NT | N y <= r].
  exact: compact_closed (@metric_hausdorff R NT) (hsys_ball_compact (r := r)).
have hsub : [set y : NT | f y <> 0] `<=` [set y : NT | N y <= r].
  by move=> y hy; rewrite /= leNgt; apply/negP => hr; exact: hy (h0 y hr).
move=> y hy; have := closureS hsub hy.
by rewrite -(proj1 (closure_id _) hc).
Qed.

(** Source for [hsys_cut_KP]: Kolasiński (2026), 3.2: f_j ∈ K(R^d)^+. *)
Lemma hsys_cut_KP j : KP (hsys_cut j).
Proof.
split; last by move=> y; exact: hsys_cut_ge0.
apply: (hsys_vanishing_compact (r := j%:R)).
  apply: (hsys_lipschitz_continuous ler01) => y z.
  by rewrite mul1r; exact: hsys_cut_lipschitz.
by move=> y hy; apply: hsys_cut_zero; exact: ltW.
Qed.

(** Source for [hsys_cut_eventually]: Kolasiński (2026), 3.2: for each
    y, f_j(y) = 1 for all large j. *)
Lemma hsys_cut_eventually (y : X) :
  exists k, forall j, (k <= j)%N -> hsys_cut j y = 1.
Proof.
have hy : 0 <= N y + 1 by rewrite addr_ge0 ?inner_norm_nonnegative.
exists (Num.bound (N y + 1)) => j hj; apply: hsys_cut_one.
have h := archi_boundP hy.
have : (Num.bound (N y + 1))%:R <= j%:R :> R by rewrite ler_nat.
by lra.
Qed.

(** Source for [hsys_cut_limit]: Kolasiński (2026), 3.2: f_j(y) → 1 as
    j → ∞. *)
Lemma hsys_cut_limit (y : X) :
  extended_order_limit (fun j => (hsys_cut j y)%:E) 1%:E.
Proof. exact: hsys_eventually_limit (hsys_cut_eventually y). Qed.

Variable V : set NT.

(** Source for [hsys_open_cut]: Kolasiński (2026), 3.4,
    φ_j(y) = min {f_j(y), j dist(y, R^d ∖ V)} for y ∈ R^d, with
    dist(y, ∅) = ∞, that is φ_j = f_j if V = R^d. *)
Definition hsys_open_cut (j : nat) (y : X) : R :=
  match pselect (~` V !=set0) with
  | left hn => Num.min (hsys_cut j y) (j%:R * MetricSetDistance.value hn y)
  | right _ => hsys_cut j y
  end.

(** Source for [hsys_open_cut_ge0]: Kolasiński (2026), 3.4: 0 <= φ_j. *)
Lemma hsys_open_cut_ge0 j y : 0 <= hsys_open_cut j y.
Proof.
rewrite /hsys_open_cut; case: pselect => [hn|_]; last exact: hsys_cut_ge0.
rewrite le_min hsys_cut_ge0 mulr_ge0 //.
exact: metric_set_distance_nonnegative (MetricSetDistance.laws hn) y.
Qed.

(** Source for [hsys_open_cut_le]: Kolasiński (2026), 3.4:
    φ_j <= f_j. *)
Lemma hsys_open_cut_le j y : hsys_open_cut j y <= hsys_cut j y.
Proof.
by rewrite /hsys_open_cut; case: pselect => [hn|_] //; rewrite ge_min lexx.
Qed.

(** Source for [hsys_open_cut_mono]: Kolasiński (2026), 3.4:
    φ_j <= φ_{j+1}. *)
Lemma hsys_open_cut_mono j y : hsys_open_cut j y <= hsys_open_cut j.+1 y.
Proof.
rewrite /hsys_open_cut; case: pselect => [hn|_]; last exact: hsys_cut_mono.
have h1 := hsys_cut_mono j y.
have h2 : j%:R * MetricSetDistance.value hn y <=
    j.+1%:R * MetricSetDistance.value hn y.
  apply: ler_wpM2r; last by rewrite ler_nat.
  exact: metric_set_distance_nonnegative (MetricSetDistance.laws hn) y.
exact: hsys_min_le2 h1 h2.
Qed.

(** Source for [hsys_open_cut_KP]: Kolasiński (2026), 3.4:
    φ_j ∈ K(R^{n+1})^+. The function is Lipschitzian with constant 1 + j
    (Federer 2.2.10) and vanishes where f_j does. *)
Lemma hsys_open_cut_KP j : KP (hsys_open_cut j).
Proof.
split; last by move=> y; exact: hsys_open_cut_ge0.
apply: (hsys_vanishing_compact (r := j%:R)); last first.
  move=> y hy; apply/eqP; rewrite eq_le hsys_open_cut_ge0 andbT.
  by rewrite -(hsys_cut_zero (ltW hy)); exact: hsys_open_cut_le.
apply: (@hsys_lipschitz_continuous _ (1 + j%:R)) => [|y z].
  by rewrite addr_ge0.
rewrite /hsys_open_cut; case: pselect => [hn|_]; last first.
  apply: le_trans (hsys_cut_lipschitz j y z) _.
  rewrite -[X in X <= _]mul1r; apply: ler_wpM2r.
    exact: inner_norm_nonnegative.
  by rewrite lerDl.
apply: le_trans (hsys_min_dist _ _ _ _) _.
rewrite mulrDl mul1r; apply: lerD; first exact: hsys_cut_lipschitz.
rewrite -mulrBr normrM ger0_norm //; apply: ler_wpM2l => //.
have h := metric_set_distance_lipschitz_one (MetricSetDistance.laws hn)
  (y : NT) (z : NT).
by rewrite real_norm_metric_distanceE in h.
Qed.

Hypothesis hV : open V.

(** Source for [hsys_open_cut_off]: Kolasiński (2026), 3.4: φ_j(y) = 0
    for y ∉ V. *)
Lemma hsys_open_cut_off j y : ~ V y -> hsys_open_cut j y = 0.
Proof.
move=> hy; rewrite /hsys_open_cut; case: pselect => [hn|hn]; last first.
  by exfalso; apply: hn; exists y.
rewrite (metric_set_distance_member (MetricSetDistance.laws hn) hy) mulr0.
by apply/min_idPr; exact: hsys_cut_ge0.
Qed.

(** Source for [hsys_open_cut_on]: Kolasiński (2026), 3.4: for y ∈ V,
    φ_j(y) = 1 for all large j, since dist(y, R^d ∖ V) > 0. *)
Lemma hsys_open_cut_on y : V y ->
  exists k, forall j, (k <= j)%N -> hsys_open_cut j y = 1.
Proof.
move=> hy; have [k hk] := hsys_cut_eventually y.
rewrite /hsys_open_cut; case: pselect => [hn|_]; last by exists k.
set t := MetricSetDistance.value hn y.
have ht : 0 < t.
  apply: (metric_set_distance_positive_outside_closed
    (MetricSetDistance.laws hn)); last by move=> /(_ hy).
  exact: open_closedC.
have hti : 0 <= t^-1 by rewrite invr_ge0 ltW.
exists (maxn k (Num.bound t^-1)) => j; rewrite geq_max => /andP [hkj hbj].
rewrite hk //; apply/min_idPl.
have h := archi_boundP hti.
have : (Num.bound t^-1)%:R <= j%:R :> R by rewrite ler_nat.
move=> hj; have hle : t^-1 * t <= j%:R * t.
  by rewrite ler_pM2r //; exact: ltW (lt_le_trans h hj).
by rewrite (mulVf (lt0r_neq0 ht)) in hle.
Qed.

End Cutoffs.

Arguments hsys_cut_KP {R d} j.
