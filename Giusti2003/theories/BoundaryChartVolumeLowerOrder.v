(** Giusti (2003), (10.10) and the regular-boundary part of
    Theorem 10.13. On a flattened spherical patch, use the
    classical coefficient differentials as representatives of
    the weak coefficient partials in the lower-order term. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates EuclideanRankOneInner EuclideanLebesgueDimensions InnerMetric InnerNorm
  RealNormUP HilbertFormCompactness Hom SymmetricForms EllipticSystemForms EllipticSymbolOperator
  CurrentMapDifferential NormDifferentialUP NormDifferentialLocal NormDifferentialDirectional
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BoundaryChartEnergyIntegral.
From Giusti2003 Require Import BoundaryChartCoefficientDerivatives BoundaryChartVolumeLinear.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartVolumeLowerOrder.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation I := [the finType of ('I_m * 'I_m * 'I_k)%type].
Local Notation J := [the finType of ('I_k * I)%type].
Local Notation e := (@coordinate_basis R m).
Local Notation v := (@coordinate_basis R k).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation size := (((m * m * k)%N)%:R*Num.sqrt k%:R).
Variable r : R.
Hypothesis hr : 0 < r.
Variable A : S_m H R^o 2.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation D := (@current_map_differential R m m strip chart).
Local Notation Aflat := (@giusti_8_5_chart_coefficient R n k r D (fun _ => A)).
Variable U : set E.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U).
Variable C : X -> S_m H R^o 2.
Hypothesis eC : forall x, U x -> C x=Aflat x.
Variable K : set E.
Hypotheses (hK : compact K) (hStrip : K `<=` strip) (hUK : U `<=` K).
Local Notation coef B j q x := (elliptic_coefficient (B x) q.1.1 j q.1.2 q.2).
Local Notation calc u F j x :=
  (\sum_(q : I) u j q x * F x (e q.1.2) q.2).

Theorem giusti_10_13_chart_volume_lower_order :
  exists (P : X -> Hom H Y) B L, 0 <= B /\ 0 <= L /\
    (forall F, NY (P 0 F) <= B*NH F) /\
    (forall x y F, K x -> K y -> NY (P y F-P x F) <= L*NX (y-x)*NH F) /\
    forall (d : 'I_k -> I -> X -> R) (F : X -> H),
      (forall j q, measure_almost_everywhere mu
        [set x : E | U x /\ exists Q, has_norm_differential NX NS U
          (fun z => coef C j q z) x Q /\ d j q x=Q (e q.1.1)]) ->
      measure_almost_everywhere mu [set x : E | forall j, P x (F x) j=calc d F j x].
Proof.
have each (p : J) : exists (D0 : X -> Hom X R^o) L, 0 <= L /\
    (forall x, strip x -> has_norm_differential NX NS strip
      (fun z => coef Aflat p.1 p.2 z) x (D0 x)) /\
    forall x y, K x -> K y -> `|D0 y (e p.2.1.1)-D0 x (e p.2.1.1)| <= L*NX (y-x).
  exact: (@giusti_10_13_chart_coefficient_partial_lipschitz R n k r hr A
    (rank (e p.2.1.1) (v p.1)) (rank (e p.2.1.2) (v p.2.2)) (e p.2.1.1) K hK hStrip).
have [D0 hD0] := choice each.
have [l hl] := choice hD0.
pose a j (q : I) x := D0 (j,q) x (e q.1.1).
pose P x := @giusti_10_13_chart_volume_linear R m k (fun j q => a j q x).
pose B0 := \sum_(p : J) Num.norm (a p.1 p.2 0).
pose L0 := \sum_(p : J) l p.
have hB0 : 0 <= B0 by rewrite /B0 sumr_ge0 // => p _; exact: normr_ge0 _.
have hL0 : 0 <= L0 by rewrite /L0 sumr_ge0 // => p _; exact: (hl p).1.
have hSize : 0 <= (size : R) := mulr_ge0 (ler0n R _) (sqrtr_ge0 _).
exists P,(size*B0),(size*L0); split; first exact: mulr_ge0 hSize hB0.
split; first exact: mulr_ge0 hSize hL0.
split.
- move=> F.
  apply: (@giusti_10_13_chart_volume_linear_bound R m k _ B0 F hB0)=> j q.
  rewrite /B0 (bigD1 (j,q)) //= lerDl.
  by apply: sumr_ge0=> p _; exact: normr_ge0 _.
split.
- move=> x y F hx hy.
  rewrite /P giusti_10_13_chart_volume_linear_difference.
  have hD j q : Num.norm (a j q y-a j q x) <= L0*NX (y-x).
    have h := (hl (j,q)).2.2 x y hx hy.
    apply: le_trans h (@ler_wpM2r R _ (inner_norm_nonnegative hX (y-x)) _ _ _).
    rewrite /L0 (bigD1 (j,q)) //= lerDl.
    by apply: sumr_ge0=> p _; exact: (hl p).1.
  rewrite -[size*L0*NX (y-x)]mulrA.
  exact: (@giusti_10_13_chart_volume_linear_bound R m k _ (L0*NX (y-x)) F
    (mulr_ge0 hL0 (inner_norm_nonnegative hX _)) hD).
move=> d F hd.
have hAll := @measure_almost_everywhere_countable R E J mu hm setT
  (fun p => [set x : E | U x /\ exists Q, has_norm_differential NX NS U
    (fun z => coef C p.1 p.2 z) x Q /\ d p.1 p.2 x=Q (e p.2.1.1)])
  (@countableP _ setT) (fun p _ => hd p.1 p.2).
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hAll)=> x hx j.
rewrite /P giusti_10_13_chart_volume_linearE.
apply: eq_bigr=> q _.
have [hUx [Q [hQ eQ]]] := hx (j,q) Logic.I.
have h := (hl (j,q)).2.1 x (hStrip (hUK hUx)).
have hR := @norm_differential_restrict R X R^o NX NS strip U
  (fun z => coef Aflat j q z) x (D0 (j,q) x) (fun z hz => hStrip (hUK hz)) (@hU x hUx) h.
have he z (hz : U z) : coef Aflat j q z = coef C j q z by rewrite eC.
have hC := @norm_differential_domain_agreement R X R^o NX NS GX U
  (fun z => coef Aflat j q z) (fun z => coef C j q z) x (D0 (j,q) x)
  he hR.
by rewrite /a eQ (@norm_differential_unique R X R^o NX NS GX GS U _ x _ _ hC hQ).
Qed.
End BoundaryChartVolumeLowerOrder.
