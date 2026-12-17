(** Federer (1969), 4.5.15, p. 511. Bounded radial truncations
    of the log-log height for the distributional derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm HilbertFormCompactness
  RealNormUP NormMetric InnerProductUP InnerNormDifferential
  RealExponentialUP RealExponentialSealed RealExponentialLaws IntervalBumpFunctions
  LipschitzUP Hom Bilinear NormDifferentialUP NormDifferentialLinear NormDifferentialLocalAgreement
  NormHigherCurveDerivativeUP LaplacianRadialProfile InnerNormalization
  SubgraphCriticalLogProfile SubgraphCriticalProfileBounds SubgraphCriticalRadialHeight.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCriticalTruncation.
Variable R : realType.
Local Notation log := (@RealExponential.logarithm R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation e := (exp 1).
Local Notation k := (@subgraph_critical_log_radius R).
Local Notation h := (@subgraph_critical_log_profile R).
Local Notation d := (@subgraph_critical_log_decay R).

Local Lemma critical_clip_lipschitz (a x y : R) :
  `|Num.max a x-Num.max a y| <= `|x-y|.
Proof.
have h1 := ler_norm (x-y).
have h2 : y-x <= `|x-y| by rewrite distrC; exact: ler_norm.
rewrite !maxEle; case: (leP a x)=> hx; case: (leP a y)=> hy;
  rewrite ler_norml; apply/andP; split; lra.
Qed.

Local Lemma critical_log_order_growth (u v : R) :
  1 <= u -> u <= v -> log v-log u <= v-u.
Proof.
move=> hu huv.
have hu0 := lt_le_trans ltr01 hu.
have hv0 := lt_le_trans hu0 huv.
have hR := real_logarithm_tangent (divr_gt0 hv0 hu0).
rewrite (real_logarithm_ratio hv0 hu0) in hR.
have eD : v/u-1 = (v-u)*u^-1.
  by rewrite mulrBl mulfV ?gt_eqF.
rewrite eD in hR.
have hInv : u^-1 <= 1 by rewrite invf_le1.
have hSub : 0 <= v-u by rewrite subr_ge0.
have hL := ler_wpM2l hSub hInv.
by rewrite mulr1 in hL; exact: le_trans hR hL.
Qed.

Local Lemma critical_log_nonexpanding (u v : R) :
  1 <= u -> 1 <= v -> `|log u-log v| <= `|u-v|.
Proof.
move=> hu hv.
have hu0 := lt_le_trans ltr01 hu.
have hv0 := lt_le_trans ltr01 hv.
case: (leP v u)=> hOrd.
- have hLog : log v <= log u by rewrite (real_logarithm_order hv0 hu0).
  have hL : 0 <= log u-log v by rewrite subr_ge0.
  have hR : 0 <= u-v by rewrite subr_ge0.
  rewrite (ger0_norm hL) (ger0_norm hR).
  exact: critical_log_order_growth hv hOrd.
- have hLog : log u <= log v by rewrite (real_logarithm_order hu0 hv0) ltW.
  have hL : log u-log v <= 0 by rewrite subr_le0.
  have hR : u-v <= 0 by rewrite subr_le0 (ltW hOrd).
  rewrite (ler0_norm hL) (ler0_norm hR) !opprB.
  exact: critical_log_order_growth hu (ltW hOrd).
Qed.

Local Lemma critical_positive_reciprocal_lipschitz (a x y : R) :
  0 < a -> a <= x -> a <= y ->
  `|x^-1-y^-1| <= (a^-1)^+2*`|x-y|.
Proof.
move=> ha hax hay.
have hx := lt_le_trans ha hax.
have hy := lt_le_trans ha hay.
have exy : x^-1-y^-1 = -(x-y)*(x^-1*y^-1).
  field; by rewrite !gt_eqF.
have hXi : 0 < x^-1 by rewrite invr_gt0.
have hYi : 0 < y^-1 by rewrite invr_gt0.
have hAi : 0 < a^-1 by rewrite invr_gt0.
have h1 : x^-1 <= a^-1 by rewrite lef_pV2 ?posrE.
have h2 : y^-1 <= a^-1 by rewrite lef_pV2 ?posrE.
rewrite exy normrM normrN (ger0_norm (mulr_ge0 (ltW hXi) (ltW hYi))) mulrC expr2.
exact: (ler_wpM2r (normr_ge0 _) (ler_pM (ltW hXi) (ltW hYi) h1 h2)).
Qed.

Local Lemma critical_profile_lipschitz_above (a x y : R) :
  0 < a -> a <= x -> a <= y ->
  `|h x-h y| <= (a^-1)^+2 * `|x-y|.
Proof.
move=> ha hx hy.
pose u r := Num.max (1+r^-1) e.
have hE : 1 <= e.
  have h := real_exponential_strict_tangent laws (oner_neq0 R).
  by lra.
have hU r : e <= u r by rewrite /u le_max lexx orbT.
have h1 r : 1 <= u r := le_trans hE (hU r).
have hL r : 1 <= log (u r).
  have he := real_exponential_positive laws 1.
  by rewrite -{1}(real_logarithm_exponential laws 1)
    (real_logarithm_order he (lt_le_trans he (hU r))).
apply: (le_trans (critical_log_nonexpanding (hL x) (hL y))).
apply: (le_trans (critical_log_nonexpanding (h1 x) (h1 y))).
have hMax := @critical_clip_lipschitz e (1+x^-1) (1+y^-1).
have eSub : 1+x^-1-(1+y^-1) = x^-1-y^-1 by ring.
rewrite /u ![Num.max (_ + _) e]maxC.
rewrite eSub in hMax.
exact: (le_trans hMax (critical_positive_reciprocal_lipschitz ha hx hy)).
Qed.

Variable n : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation XN := (real_norm_metric_space hN).
Local Notation YN := (real_norm_metric_space hAbs).
Local Notation f := (@subgraph_critical_height R n).
Local Notation G := (@subgraph_critical_gradient R n).

(** Source for [subgraph_critical_truncation]: the radial profile
    in Federer 4.5.15, p. 511, held at height h(a) on the ball of
    radius a to pass to the weak derivative. *)
Definition subgraph_critical_truncation (a : R) (x : X) : R :=
  h (Num.max a (N x)).
Local Notation fA := subgraph_critical_truncation.

(** Source for [subgraph_critical_truncation_lipschitz]: bounded
    truncation of the exact radius formula of Federer 4.5.15,
    p. 511. Its global Lipschitz constant is bounded by a^(-2). *)
Lemma subgraph_critical_truncation_lipschitz (a : R) :
  0 < a -> @is_locally_metric_lipschitz R XN YN setT (fA a).
Proof.
move=> ha x _.
exists setT; split; first exact: filterT.
exists ((a^-1)^+2); split; first by rewrite exprn_gt0 ?invr_gt0.
split; first exact: sqr_ge0.
move=> y z _ _.
change (`|fA a y-fA a z| <= (a^-1)^+2*N (y-z)).
have hAy : a <= Num.max a (N y) by rewrite le_max lexx.
have hAz : a <= Num.max a (N z) by rewrite le_max lexx.
apply: (le_trans (critical_profile_lipschitz_above ha hAy hAz)).
apply: (ler_wpM2l (sqr_ge0 _)).
exact: (le_trans (critical_clip_lipschitz a (N y) (N z))
  (inner_norm_reverse_triangle ip y z)).
Qed.

(** Source for [subgraph_critical_truncation_value]: the
    positive-radius truncation of Federer's height, 4.5.15,
    p. 511, agrees with it outside the truncation ball. *)
Lemma subgraph_critical_truncation_value (a : R) (x : X) :
  0 < a -> a <= N x -> fA a x = f x.
Proof.
move=> ha hx; rewrite /fA max_r //.
symmetry; exact: (subgraph_critical_height_positive_radius (lt_le_trans ha hx)).
Qed.

(** Source for [subgraph_critical_truncation_bound]: the radial
    log-log height of Federer 4.5.15, p. 511, dominates all
    bounded radial truncations away from the single origin. *)
Lemma subgraph_critical_truncation_bound (a : R) (x : X) :
  0 < a -> 0 < N x -> 0 <= fA a x <= f x.
Proof.
move=> ha hx; apply/andP; split.
- apply: subgraph_critical_log_profile_nonnegative.
  by rewrite lt_max ha.
- rewrite (subgraph_critical_height_positive_radius hx).
  apply: subgraph_critical_log_profile_antitone hx _.
  by rewrite le_max lexx orbT.
Qed.

(** Source for [subgraph_critical_truncation_differential]: the
    derivative Df in the example of Federer 4.5.15, p. 511,
    with the constant inner ball removed. *)
Lemma subgraph_critical_truncation_differential (a : R) (x : X) :
  0 < a < k -> N x != a -> N x != k ->
  has_norm_differential N abs setT (fA a) x
    (inner_functional (if a < N x < k then G x else 0)).
Proof.
move=> /andP [ha hak] hxa hxk.
have hNear v : `|N (x+v)-N x| <= N v.
  have e : x+v-x = v by rewrite addrAC subrr add0r.
  by have h' := inner_norm_reverse_triangle ip (x+v) x; rewrite e in h'.
have hFull : norm_domain_interior N setT x.
  exists 1; split; first exact: ltr01. by move=> v hv.
have hConst c : has_norm_differential N abs setT (fun _ : X => c) x (inner_functional (0 : X)).
  have e0 : inner_functional (0 : X) = 0.
    apply: hom_ext=> v.
    change (euclidean_inner_product (0 : X) v = 0).
    exact: (bil0l (inner_bilinear ip)).
  rewrite e0; exact: (@norm_differential_constant R X R^o N abs hN hAbs setT x c hFull).
case: (ltP (N x) a)=> hxLo.
- have hOutside : (a < N x < k) = false by rewrite ltNge (ltW hxLo).
  rewrite hOutside.
  apply: (@norm_differential_local_agreement R X R^o N abs hN setT setT _ _ x _
    (a-N x) _ _ _ (hConst (h a))).
  - by rewrite subr_gt0.
  - by move=> v hv.
  - move=> v hv _; rewrite /fA max_l //.
    have hV := ler_norm (N (x+v)-N x); have hN0 := hNear v; lra.
- have hax : a < N x by rewrite lt_neqAle eq_sym hxa hxLo.
  case: (ltP (N x) k)=> hxHi.
  + rewrite hax /=.
    have hx : 0 < N x < k by rewrite (lt_trans ha hax) hxHi.
    have hDiff := @subgraph_critical_height_differential R n x hx.
    have eD : hom_comp (@scalar_coefficient_linear_map R R^o (-d (N x)))
        (inner_norm_gradient ip x) = inner_functional (G x).
      apply: hom_ext=> v; rewrite hom_compE /subgraph_critical_gradient hx /inner_normalize.
      change ((N x)^-1 * euclidean_inner_product x v * -d (N x) =
        euclidean_inner_product ((-d (N x)) *: ((N x)^-1 *: x)) v).
      rewrite !(bilZl (inner_bilinear ip)).
      change ((N x)^-1*euclidean_inner_product x v*(-d (N x)) =
        (-d (N x))*((N x)^-1*euclidean_inner_product x v)).
      exact: mulrC.
    rewrite eD in hDiff.
    pose s := Num.min (N x-a) (k-N x).
    have hs : 0 < s by rewrite /s lt_min !subr_gt0 hax hxHi.
    have hInside v : N v < s -> a < N (x+v) < k.
      rewrite /s lt_min=> /andP [hV1 hV2].
      have hN0 := hNear v; move: hN0; rewrite ler_norml=> /andP [hN1 hN2].
      apply/andP; split; lra.
    apply: (@norm_differential_local_agreement R X R^o N abs hN _ setT _ _ x _
      s hs _ _ hDiff).
    * move=> v hv; split; first by [].
      move=> _; have [h1 h2] := andP (hInside v hv).
      by rewrite /= (lt_trans ha h1) h2.
    * move=> v hv _; symmetry; exact: (subgraph_critical_truncation_value ha (ltW (andP (hInside v hv)).1)).
  + have hkx : k < N x by rewrite lt_neqAle eq_sym hxk hxHi.
    rewrite ?andbF.
    apply: (@norm_differential_local_agreement R X R^o N abs hN setT setT _ _ x _
      (N x-k) _ _ _ (hConst 0)).
    * by rewrite subr_gt0.
    * by move=> v hv.
    * move=> v hv _; rewrite /fA; symmetry; apply: subgraph_critical_log_profile_outer.
      have hSmall : k <= N (x+v).
        have hN0 := hNear v; move: hN0; rewrite ler_norml=> /andP [hL _]; lra.
      by rewrite le_max hSmall orbT.
Qed.
End SubgraphCriticalTruncation.
