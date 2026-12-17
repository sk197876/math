(** Federer (1969), 4.3.11, p. 449: the pointwise density
    uses small-distortion coordinate charts. Normalize their
    actual injective differential by 1.7.1, p. 28, and use
    3.1.1 and 3.1.3, pp. 209–213, for the bound on increments.
    The coordinate systems are those of 3.1.22, pp. 235–236. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormLinearDomainLaws NormClassOneUP NormClassZeroTopology NormMetricScaleContinuity
  NormDifferentialLinear NormDifferentialSubtraction NormDifferentialConvexBound
  NormFiniteLinearBound NormBoundedLinearTopology FiniteNormEquivalence
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness FiniteCoordinates
  InnerProductPullback InnerNorm InnerMetric InnerNormTopologyAdapters HilbertDiagonalDominance InnerConvex
  FiniteInnerChart FiniteInnerChartUP MetricBiLipschitzUP MetricClosedBalls
  SliceTransverseMetricDensity HausdorffMeasure MeasureRestriction MetricDensities
  PartialFunctionUP PartialFunctionBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartDistortion.
Variable R : realType.
Variables m N : nat.
Local Notation E d := (R_n R d).
Local Notation B d := (@euclidean_inner_product R d).
Local Notation hB d := (@euclidean_inner_productP R d).
Local Notation Nrm d := (inner_norm (hB d)).
Local Notation hN d := (inner_norm_real_norm (hB d)).
Local Notation XT d := (real_norm_metric_space (hN d)).
Local Notation IT d := (inner_metric_space (hB d)).
Local Notation Full d := (@setT (E d)).
Variables (O : set (E N)) (V : set (E m)) (A : set (E N)).
Variables (F : E m->E N) (P : E N->E m) (D : E m->Hom (E m) (E N)).
Variable u : E m.
Local Notation x := (F u).
Hypotheses (hu : V u) (hD : injective (D u))
  (hF : is_norm_class_one_field (Nrm m) (Nrm N) V F D)
  (hP : norm_class_zero (Nrm N) (Nrm m) O P)
  (hInto : forall v, V v -> A (F v) /\ O (F v) /\ P (F v)=v)
  (hOut : forall y, A y -> O y -> V (P y) /\ F (P y)=y).
Local Notation H := (@hausdorff_measure R (IT N) m).

(** Source for [slice_transverse_chart_small_distortion]: the
    pointwise choice of chart for Federer 4.3.11, p. 449, with
    the two Lipschitz bounds of 3.2.17, p. 254. *)
Theorem slice_transverse_chart_small_distortion l : 1<l ->
  exists (G : IT m->IT N) (K : set (IT m)) (v : IT m) (O0 : set (IT N)),
    nbhs v K /\ open O0 /\ O0 x /\ @is_metric_bilipschitz_bound R (IT m) (IT N) K G l /\
    G v=x /\ (G @` K) `&` O0=A `&` O0.
Proof.
move=> hl.
have hl0 : 0<l := lt_trans ltr01 hl.
pose J := D u.
pose C a b := B N (J a) (J b).
pose hC := @inner_product_linear_pullback R (E m) (E N) (B N) (hB N) (hom_as_linear J) hD.
pose NC := inner_norm hC.
pose hNC := inner_norm_real_norm hC.
have [e [p hp]] := @finite_inner_chart_exists R (E m) C hC m
  (@coordinate_basis R m) (@coordinate_basisP R m).
have eIso w : Nrm N (J (e w))=Nrm m w.
  rewrite -(@inner_pullback_norm R (E m) (E N) (B N) (hB N) (hom_as_linear J) hD (e w)).
  exact: (@finite_inner_chart_norm R (E m) C hC m e p hp w).
have [c hc hCap] := @finite_norm_comparison R (E m) NC (Nrm m) hNC (hN m) m
  (@coordinate_basis R m) (@coordinate_basisP R m).
pose eps := Num.min (l-1) (1-l^-1).
have heL : 0<l-1 by rewrite subr_gt0.
have heE : 0<1-l^-1 by rewrite subr_gt0 invf_lt1.
have heps : 0<eps by rewrite /eps lt_min heL heE.
have heL0 : eps<=l-1 by rewrite /eps ge_min lexx.
have heE0 : eps<=1-l^-1 by rewrite /eps ge_min lexx orbT.
pose t := eps/c.
have ht : 0<t := divr_gt0 heps hc.
have [a [ha hA]] := @norm_class_one_continuity R (E m) (E N) (Nrm m) (Nrm N)
  V F D hF u hu t ht.
have [b [hb hBv]] := (norm_class_one_zero hF hu).1.
pose r := Num.min a b.
have hr : 0<r by rewrite /r lt_min ha hb.
pose W := [set w : E m | Nrm m (w-u)<r].
have hWv : W `<=` V.
  move=> w hw; change (is_true (Nrm m (w-u)<r)) in hw.
  move: hw; rewrite /r lt_min=> /andP [_ hW].
  by have h := hBv (w-u) hW; rewrite addrC subrK in h.
have hCvx : is_inner_convex W.
  exact: (@norm_open_ball_convex R (E m) (Nrm m) (hN m) u r).
have hJb := @norm_finite_linear_bounded R (E m) (E N) (Nrm m) (Nrm N) (hN m) (hN N)
  m (@coordinate_basis R m) (@coordinate_basisP R m) J.
pose F0 w := F w-J w.
have hRem : forall x0 y0, W x0 -> W y0 -> Nrm N (F0 x0-F0 y0)<=t*Nrm m (x0-y0).
  apply: (@norm_differential_convex_bound R (E m) (E N) (Nrm m) (Nrm N) (hN m) (hN N)
    V W F0 t hCvx (ltW ht)).
  move=> w hw.
  have hwV := @hWv w hw.
  have hW : Nrm m (w-u)<a.
    move: hw; change (is_true (Nrm m (w-u)<r) -> is_true (Nrm m (w-u)<a)).
    by rewrite /r lt_min=> /andP [] .
  exists (D w-J); split.
  - apply: (@norm_differential_subtract R (E m) (E N) (Nrm m) (Nrm N) (hN m) (hN N)
      V F J w (D w) J (norm_class_one_differential hF hwV)).
    exact: (@norm_differential_linear R (E m) (E N) (Nrm m) (Nrm N) (hN m) (hN N)
      V w J (norm_class_one_zero hF hwV).1 hJb).
  move=> w0; have he : u+(w-u)=w by rewrite addrC subrK.
  have hL : V (u+(w-u)) by rewrite he.
  by have h := hA (w-u) hL hW w0; rewrite he in h.
pose G (v : E m) := F (e v).
pose K := (fun v : IT m=>e v) @^-1` W.
pose v : IT m := p u.
pose U0 := O `&` (P @^-1` W).
have huw : W u by change (is_true (Nrm m (u-u)<r)); rewrite subrr inner_norm0.
have hE := @norm_finite_linear_bounded R (E m) (E m) (Nrm m) (Nrm m) (hN m) (hN m)
  m (@coordinate_basis R m) (@coordinate_basisP R m) e.
have hTopE : continuous (fun q : IT m=>(e q:IT m)).
  have [L [hL0 hL]] := hE.
  apply: (@metric_fixed_lipschitz_continuous R (IT m) (IT m) _ L hL0)=> q w.
  change (is_true (Nrm m (e q-e w)<=L*Nrm m (q-w))).
  by rewrite -linearB; exact: hL.
have hOpW : @open (XT m) W.
  have eW : W = [set z : XT m | mdist (u:XT m) z<r].
    have eDist (z : XT m) : mdist (u:XT m) z=Nrm m (z-u).
      by rewrite real_norm_metric_distanceE (real_seminorm_subtract (hN m).1).
    apply/seteqP; split=> z.
    - change (is_true (Nrm m (z-u)<r) -> is_true (mdist (u:XT m) z<r)).
      by rewrite eDist.
    change (is_true (mdist (u:XT m) z<r) -> is_true (Nrm m (z-u)<r)).
    by rewrite eDist.
  by rewrite eW; exact: metric_open_ball_open.
have hvK : nbhs v K.
  have hOp : @open (IT m) W := (@inner_norm_openP R (E m) (B m) (hB m) W).1 hOpW.
  apply: (@hTopE v W); apply: open_nbhs_nbhs; split=> //.
  by rewrite /v (finite_inner_chart_right_inverse hp).
have hOpen : @open (XT N) U0.
  rewrite openE=> w [hw hw0].
  have hPO := @norm_class_zero_domain_open R (E N) (E m) (Nrm N) (Nrm m) (hN N) O P hP.
  have hN0 := @norm_class_zero_continuous_at R (E N) (E m) (Nrm N) (Nrm m) (hN N) (hN m)
    O P w hP hw W (open_nbhs_nbhs (conj hOpW hw0)).
  exact: (@filterI _ _ (nbhs_filter w) _ _ (open_nbhs_nbhs (conj hPO hw)) hN0).
have hx : U0 x.
  have [_ [hxO ep]] := @hInto u hu.
  by split=> //; change (W (P x)); rewrite ep.
have hLips : @is_metric_bilipschitz_bound R (IT m) (IT N) K G l.
  suff hBoth : forall q w : IT m, K q -> K w ->
      mdist (G q : IT N) (G w)<=l*mdist q w /\ mdist q w<=l*mdist (G q : IT N) (G w).
    split; first by split; [exact: ltW hl0|move=> q w hq hw; exact: (@hBoth q w hq hw).1].
    by move=> q w hq hw; exact: (@hBoth q w hq hw).2.
  move=> q w hq hw.
  pose a0 := F (e q)-F (e w).
  pose d0 := J (e q-e w).
  have eD0 : Nrm N d0=Nrm m (q-w).
    by rewrite /d0 -linearB; exact: eIso.
  have hB0 : Nrm N (a0-d0)<=eps*Nrm m (q-w).
    have e0 : F0 (e q)-F0 (e w)=a0-d0.
      rewrite /F0 /a0 /d0 (linB (hom_linear J)).
      pose a1 := F (e q).
      pose b1 := J (e q).
      pose c1 := F (e w).
      pose d1 := J (e w).
      change ((a1-b1)-(c1-d1)=(a1-c1)-(b1-d1)).
      by rewrite (opprB c1 d1) (opprB b1 d1) [d1-c1]addrC [d1-b1]addrC addrACA.
    have hh := @hRem (e q) (e w) hq hw.
    rewrite e0 in hh; apply: le_trans hh _.
    have hC0 := @hCap (e q-e w).
    change (is_true (Nrm m (e q-e w)<=c*NC (e q-e w))) in hC0.
    rewrite /NC in hC0.
    rewrite (@inner_pullback_norm R (E m) (E N) (B N) (hB N) (hom_as_linear J) hD) in hC0.
    change (is_true (Nrm m (e q-e w)<=c*Nrm N d0)) in hC0.
    have hS := ler_wpM2l (ltW ht) hC0.
    by move: hS; rewrite eD0 mulrA /t (divfK (lt0r_neq0 hc)).
  rewrite !inner_metric_distanceE.
  change (is_true (Nrm N a0<=l*Nrm m (q-w)) /\ is_true (Nrm m (q-w)<=l*Nrm N a0)).
  have hq0 := inner_norm_nonnegative (hB m) (q-w).
  have hUp := real_seminorm_triangle (hN N).1 d0 (a0-d0).
  rewrite addrC subrK eD0 in hUp.
  have hLow := real_seminorm_triangle (hN N).1 a0 (-(a0-d0)).
  have eLow : a0+(- (a0-d0))=d0 by rewrite opprB addrCA subrr ?add0r ?addr0.
  rewrite eLow (real_seminorm_negate (hN N).1) eD0 in hLow.
  have heq : Nrm m (q-w)+eps*Nrm m (q-w)=(1+eps)*Nrm m (q-w) by rewrite mulrDl mul1r.
  split.
  - have hU0 := le_trans hUp (lerD (lexx _) hB0).
    have hL0 : 1+eps<=l.
      by have h := lerD (lexx (1:R)) heL0; rewrite [1+(l-1)]addrC subrK in h.
    rewrite heq in hU0.
    exact: (le_trans hU0 (ler_wpM2r hq0 hL0)).
  have hb1 : (1-eps)*Nrm m (q-w)<=Nrm N a0.
    have h := le_trans hLow (lerD (lexx _) hB0); rewrite mulrBl mul1r; lra.
  have hLe : l^-1<=1-eps by lra.
  have hh := le_trans (ler_wpM2r hq0 hLe) hb1.
  have h := ler_wpM2l (ltW hl0) hh.
  by rewrite mulrA mulfV ?gt_eqF // mul1r in h.
exists G,K,v,U0; split=> //.
split; first exact: (@inner_norm_openP R (E N) (B N) (hB N) U0).2 hOpen.
split=> //; split=> //; split.
- by rewrite /G /v (finite_inner_chart_right_inverse hp).
apply/seteqP; split=> w.
- move=> [[q hq <-] ho]; split=> //; exact: (@hInto (e q) (@hWv (e q) hq)).1.
move=> [hw ho]; split=> //.
pose q : IT m := p (P w).
exists q.
- by rewrite /K /q /= (finite_inner_chart_right_inverse hp); exact: ho.2.
by rewrite /G /q (finite_inner_chart_right_inverse hp); exact: (@hOut w hw ho.1).2.
Qed.

(** Source for [slice_transverse_chart_density_one]: unit density at
    the actual interior manifold point in Federer 4.3.11, p. 449. *)
Corollary slice_transverse_chart_density_one :
  partial_function_graph (@metric_density R (IT N) m (measure_restrict H A)) x 1%E.
Proof. exact: (@slice_transverse_metric_density_one R m N A x slice_transverse_chart_small_distortion). Qed.
End ChartDistortion.
