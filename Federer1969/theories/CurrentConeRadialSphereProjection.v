(** Federer (1969), 4.3.14, p. 454. A smooth extension of the
    normalization in a neighbourhood of the unit sphere kills
    the radial direction in its original differential. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology num_normedtype lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormBoundedLinearTopology NormRegularity NormRegularityLocal
  NormRegularityOperations NormRegularityBilinear NormDifferentialDirectional NormedCurveDerivativeUP
  InnerNorm InnerNormalization InnerNormalizationSmooth HilbertFormCompactness
  CurrentOpenIdentitySmooth CurrentMapDifferential
  SmoothCompactSet SmoothCompactCutoffUP SmoothCompactCutoffSealed CompactSupportFunctionUP
  CurrentConeRadialSmooth.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialSphereProjection.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hN).
Local Notation U := (@setT X).
Local Notation P := [set x : XT | x != (0 : X)].
Local Notation Abs := (fun t : R^o => `|t|).

Local Lemma current_cone_normalize_positive_scale (a : R) x :
  0<a -> inner_normalize ip (a *: x) = inner_normalize ip x.
Proof.
move=> ha.
by rewrite /inner_normalize inner_normZ (gtr0_norm ha) invfM scalerA
  mulrAC mulVf ?(gt_eqF ha) // mul1r.
Qed.

(** Federer (1969), 1.7.1, p. 28, normalization by the Euclidean
    norm, and 3.1.1, p. 209, the original directional quotient.
    In a punctured open set where the map is normalization, the
    quotient in the radial direction is zero on an interval.
    This is the projection used on the boundary of the cap in
    Federer 4.3.14, p. 454. *)
Lemma current_cone_radial_normalize_differential_zero (G : X -> X) (W : set XT) :
  norm_class_all_orders hN hN U G ->
  @open XT W -> (forall x, W x -> G x = inner_normalize ip x) ->
  forall x, W x -> @current_map_differential R n n U G x x = 0.
Proof.
move=> hG hW hNorm x hx.
pose L := @current_map_differential R n n U G x.
have hL := @current_map_differential_actual R n n U G hG x Logic.I.
have hDiff := @norm_differential_directional_limit R X X N N hN hN U G x L hL x.
have h0 : punctured_norm_limit N (fun t => t^-1 *: (G (x+t*:x)-G x)) 0.
  move=> e he.
  have hNb : nbhs (x : XT) W by move: hW; rewrite openE=> h; exact: h x hx.
  have [r hr hB] := (metricType_numDomainType.nbhs_mdistP (x : XT) W).1 hNb.
  have hN0 := inner_norm_nonnegative ip x.
  pose delta := Num.min (1/2) (r/(N x+1)).
  have hTwo : (0 < (2%:R : R))%R by rewrite ltr0n.
  have hN1 : 1 <= N x+1 by rewrite lerDr.
  have hNX1 : 0 < N x+1 := lt_le_trans ltr01 hN1.
  have hd : 0<delta by rewrite /delta lt_min !divr_gt0.
  exists delta; split; first exact hd.
  move=> t /andP [_ ht].
  have hT1 : `|t| < 1/2.
    apply: lt_le_trans ht _; by rewrite /delta ge_min lexx.
  have hT2 : `|t| < r/(N x+1).
    apply: lt_le_trans ht _; by rewrite /delta ge_min lexx orbT.
  have htPos : 0 < 1+t.
    have hHalf : (1 / (2%:R : R) < 1)%R by rewrite ltr_pdivrMr // mul1r ltr1n.
    have hNeg : -t < 1.
      apply: le_lt_trans (ler_norm (-t)) _.
      rewrite normrN; exact: (lt_trans hT1 hHalf).
    by rewrite -subr_gt0 opprK in hNeg.
  have hY : W (x+t*:x).
    apply: hB.
    change (mdist (x : XT) ((x+t*:x) : XT) < r).
    rewrite real_norm_metric_distanceE opprD addrA subrr add0r inner_normN inner_normZ.
    have h : `|t| * (N x+1) < r by move: hT2; rewrite ltr_pdivlMr.
    have hle : N x <= N x+1 by rewrite lerDl ler01.
    exact: (le_lt_trans (ler_wpM2l (normr_ge0 _) hle) h).
  have hE : G (x+t*:x)=G x.
    have eScale : x+t*:x=(1+t)*:x by rewrite scalerDl scale1r.
    by rewrite (hNorm _ hY) (hNorm _ hx) eScale
      current_cone_normalize_positive_scale.
  by rewrite hE subrr scaler0 subrr inner_norm0.
exact: (@punctured_norm_limit_unique R X N hN _ _ _ hDiff h0).
Qed.

(** Federer (1969), 4.1.1, pp. 344–345, supplies a cutoff away
    from zero, where normalization has the smooth class from
    3.1.11, pp. 221–222. The resulting smooth map is the identity
    on the unit sphere and constant along rays locally there. *)
Lemma current_cone_radial_normalize_smooth_replacement (K : set XT) :
  @compact XT K -> K `<=` P ->
  exists (G:X->X) (W:set XT), norm_class_all_orders hN hN U G /\
    @open XT W /\ K `<=` W /\ W `<=` P /\
    forall x, W x -> G x = inner_normalize ip x.
Proof.
move=> hK hOff.
pose hP := @current_cone_punctured_interior R n.
pose L := @Build_smooth_compact_set R X N hN P K hOff hK.
pose q := @SmoothCompactCutoff.value R X N hN n (@coordinate_basis R n)
  (@coordinate_basisP R n) P L hP.
pose hq := @SmoothCompactCutoff.laws R X N hN n (@coordinate_basis R n)
  (@coordinate_basisP R n) P L hP.
pose G x := q x *: inner_normalize ip x.
have hG : norm_class_all_orders hN hN U G.
  move=> j; apply: norm_class_local_representatives=> x _.
  case: (pselect (P x))=> hx.
  - exists P,G; split=> //; split; first by [].
    split=> //.
    apply: (@norm_class_scalar_product R X X N N hN hN P q (inner_normalize ip) j).
    + exact: (@norm_class_open_restriction R X R^o N Abs hN
        (@scalar_absolute_value_norm R) U P q j (fun _ _=>Logic.I) hP (smooth_cutoff_class hq j)).
    exact: (inner_normalize_norm_class (@current_open_identity_smooth R n P hP j)
      (fun x hx=>hx)).
  pose W := ~` (@real_function_support R XT q).
  have hW := closed_openC (@real_function_support_closed R XT q).
  have hSupport : @real_function_support R XT q `<=` P := smooth_cutoff_support_in_domain hq.
  have hxW : W x.
    move=> hx'; apply: hx.
    exact: (hSupport x hx').
  exists W,(fun _ => 0); split=> //; split; first by [].
  split; last by move=> y hy; rewrite /G (@real_function_zero_off_support R XT q y hy) scale0r.
  apply: norm_class_constant=> y hy.
  exact: (@norm_domain_interior_neighbourhood R X N hN W y).2 (open_nbhs_nbhs (conj hW hy)).
have [V [hV [hKV hOne]]] := smooth_cutoff_neighbourhood_plateau hq.
exists G,(V `&` P); split=> //.
split; first exact: openI hV (@current_cone_punctured_open R n).
split; first by move=> x hx; split; [exact: hKV x hx|exact: hOff x hx].
split; first by move=> x hx; exact: hx.2.
move=> x hx.
have e : q x = 1 := hOne x hx.1.
change (q x *: inner_normalize ip x = inner_normalize ip x).
by rewrite e scale1r.
Qed.
End CurrentConeRadialSphereProjection.
