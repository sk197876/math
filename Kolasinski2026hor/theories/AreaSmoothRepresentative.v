(** MK2, Lemma 7.6. The original weak solution has one
    smooth representative on the entire open Dirichlet ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerNorm InnerMetric InnerNormedTopology
  HilbertFormCompactness RealNormUP CoveringFamilyUP MetricClosedBalls NormRegularity NormRegularityLocal NormRegularityOperations
  NormDifferentialUP NormClassOneUP DifferenceQuotientBasics
  CurrentMapDifferential FiniteCoordinates SymmetricForms EllipticSystemForms
  HolderConstant MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction RestrictedApproximateTangent TotalScalarLpUP.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification MollificationLpRestriction.
From Giusti2003 Require Import BoundaryWeakDerivativeRestriction.
From MK2 Require Import AreaRegularityBootstrap AreaSobolevContinuousVector EllipticOperators.
From MK2 Require Import AreaClassicalRepresentativeGluing AreaInteriorHolderLocality
  AreaRepresentativeStationarity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothRepresentative.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation B a r := [set x : T | NX (x-a) < r].
Local Notation hB a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation L W p := (total_scalar_lp (mu W) p%:E).
Local Notation e := (@coordinate_basis R m).
Local Notation Wk a r i := (has_weak_derivative (hB a r) (gt_one_coordinate_multiindex i)).
Local Notation D := (@current_map_differential R m k).
Variable a : T.

Theorem mk2_7_6_smooth_solution_on_original_ball (r : R) (u : X -> Y) (F : X -> H)
    (G : H -> R^o) (dG : H -> Hom H R^o) (Hess : H -> S_m H R^o 2) (lam : R) :
  (0 < m)%N -> 0 < r -> 0 < lam ->
  norm_class_all_orders GH GS setT G ->
  (forall z, has_norm_differential NH NS setT G z (dG z)) ->
  (forall s u0, exists L : Hom H R^o,
    has_norm_differential NH NS setT (fun t => dG t u0) s L /\
    forall v, L v = Hess s [tuple u0; v]) ->
  (forall s t, lam*NH t ^+ 2 <= elliptic_form_value (Hess s) t t <= lam^-1*NH t ^+ 2) ->
  @mk2_6_2_L_action R m k (B a r) (hB a r) (B a r) dG F 0 ->
  (forall j, L (B a r) (2:R) (fun x => u x j)) ->
  (forall i j, L (B a r) (2:R) (fun x => F x (e i) j) /\
    Wk a r i (fun x => u x j) (fun x => F x (e i) j)) ->
  (forall s, 0 < s -> s < r -> forall i j l, exists w,
    L (B a s) (2 * m%:R) w /\ Wk a s l (fun x => F x (e i) j) w) ->
  exists v : X -> Y,
    norm_class_all_orders GX GY (B a r) v /\
    measure_almost_everywhere (mu (B a r)) [set x : T | v x=u x] /\
    measure_almost_everywhere (mu (B a r)) [set x : T | D (B a r) v x=F x].
Proof.
move=> hm0 hr hlam hG hdG hH hEll hSta hu hF hW.
pose p : R := 2 * m%:R.
have hmP : m%:R < p by rewrite /p -{1}[m%:R]mul1r ltr_pM2r ?ltr1n ?ltr0n.
have hLocal s : 0 < s -> s < r ->
    exists (v : X -> Y) (Dv : X -> H),
      is_norm_class_one_field NX NY (B a s) v Dv /\
      measure_almost_everywhere (mu (B a s)) [set x : T | v x=u x] /\
      measure_almost_everywhere (mu (B a s)) [set x : T | Dv x=F x].
  move=> hs hsr.
  pose t := (s+r)/2.
  have hst : s < t by rewrite /t; lra.
  have ht := lt_trans hs hst.
  have htr : t < r by rewrite /t; lra.
  have hSub : B a t `<=` B a r by move=> x hx; exact: lt_trans hx htr.
  have hu2 j := (@gt_ball_lp_restriction R m a 2 t r _ (ler1n R 2) (ltW htr) (hu j)).1.
  have hF2 i j : L (B a t) (2:R) (fun x => F x (e i) j) /\
      Wk a t i (fun x => u x j) (fun x => F x (e i) j).
    split; first exact (@gt_ball_lp_restriction R m a 2 t r _ (ler1n R 2) (ltW htr) (hF i j).1).1.
    exact: (@giusti_10_3_weak_derivative_restrict R m (B a t) (B a r) (hB a t) (hB a r)
      hSub 1%N (gt_one_coordinate_multiindex i) _ _ (hF i j).2).
  pose J := [the finType of (('I_m * 'I_k) * 'I_m)%type].
  have [w hw] := choice (fun z : J => hW t ht htr z.1.1 z.1.2 z.2).
  exact: (@mk2_7_6_continuous_weak_hessian_vector R m k a s t p u F
    (fun i j l => w ((i,j),l)) hm0 hmP hs hst hu2 hF2 (fun i j l => hw ((i,j),l))).
have [v [hv [hvAE hDAE]]] := @mk2_7_6_glue_class_one_representatives R m k a r u F hr hLocal.
exists v; split; last exact (conj hvAE hDAE).
pose U := B a r.
have hLoc := @mk2_7_6_locally_holder_classical_gradient R m k a r p u v F hm0 hr hmP hu hF hW hv hvAE.
have eP : 1 - m%:R / p = 1 / 2.
  have hm : (m%:R:R) != 0 by rewrite pnatr_eq0 -lt0n.
  have he : (m%:R:R) / (2 * m%:R) = 1 / 2.
    by rewrite [2 * m%:R]mulrC invfM mulrA mulfV ?mul1r.
  have hHalf : (1/2:R)+1/2 = 1 by rewrite -splitr.
  rewrite /p he.
  transitivity ((1/2:R)+1/2-1/2); first by rewrite hHalf.
  by rewrite addrK.
move=> j; apply: norm_class_local=> b hb.
have [s [hs [hS hHolder]]] := hLoc b hb.
pose V := B b s.
exists V; split.
- change (NX (b-b)<s); by rewrite subrr inner_norm0.
split; first exact hS.
have hV1 := norm_class_open_restriction hS (hB b s) hv.
have hVOpen : @open T V.
  have eV : V=@metric_open_ball R T b s.
    by apply/seteqP; split=> x; rewrite /V /metric_open_ball /= metric_sym inner_metric_distanceE.
  by rewrite eV; exact: metric_open_ball_open.
have eMu : measure_restrict (mu U) V=mu V by rewrite measure_restrict_intersection setIidr ?hS.
have hAE : measure_almost_everywhere (mu V) [set x : T | D V v x=F x].
  have h := @measure_restrict_almost_everywhere R T (mu U) (hm U) V _ hDAE.
  rewrite eMu in h.
  apply: (@measure_almost_everywhere_mono R T (mu V) (hm V) _ _ _
    (@measure_almost_everywhere_and R T (mu V) (hm V) _ _ h
      (@measure_restrict_almost_everywhere_set R T Leb hLeb V)))=> x [he hx].
  exact (etrans (@current_map_differential_open_subset R m k U V v x hv hS (hB b s hx)) he).
have hEq := @mk2_7_6_representative_stationarity R m k V U (hB b s) (hB a r)
  (@gt_ball_lebesgue_measurable R m b s) hS dG F (D V v) v hSta
  (current_map_differential_class_one_field hV1) hAE.
rewrite eP in hHolder.
exact: (@mk2_7_6_smooth_from_holder_solution R m k G dG Hess lam V v hm0 hlam hG hdG hH hEll
  hVOpen hV1 hHolder hEq j).
Qed.
End SmoothRepresentative.
