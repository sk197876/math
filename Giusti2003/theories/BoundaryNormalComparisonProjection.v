(** Giusti (2003), section 10.2, equations (10.29) and (10.31).
    Control the removal of tangential columns of an arbitrary
    constant comparison by their separate square bounds. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner FiniteCoordinates CoordinateProjection InnerNorm InnerMetric InnerProductUP
  HilbertFormCompactness RealNormUP Hom HomCompositionDeterminant FiniteNormMetricPolish
  EllipticIntegrationByParts NormHigherCurveDerivativeUP FieldCoordinateFunctional ClassOneWeakHarmonic MeasureUP MeasureIntegralUP MeasurableFunctionUP
  MeasurableTotalBasic SummableRealFunctionUP PartialFunctionBasic
  MeasureIntegralGraphEquivalence FiniteMeasureBoundedNorm RadialHolderExtensionPolar.
From Giusti2003 Require Import BoundaryNormalAffineTests BoundaryTraceDifferenceMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryNormalComparisonProjection.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation e := (@coordinate_basis R m).
Local Notation d := (@coordinate_basis R k).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation T := (inner_metric_space hH).
Local Notation N := (inner_norm hH).
Local Notation G := (inner_norm_real_norm hH).
Local Notation normal := (@giusti_10_25_normal_affine_gradient R n k).
Local Notation projection L := (normal (L (e ord0))).

Local Lemma giusti_10_29_normal_comparison_column (L : H) (i : 'I_m) j :
  (L-projection L) (e i) j = if i == ord0 then 0 else L (e i) j.
Proof.
have eSub (P Q : H) x : (P-Q) x = P x-Q x.
  have he : (P-Q) x+Q x = P x by rewrite -hom_addE subrK.
  by rewrite -he addrK.
have eP : projection L (e i) = (e i ord0)*:L (e ord0).
  by rewrite /giusti_10_25_normal_affine_gradient hom_compE /field_coordinate_functional /scalar_coefficient_linear_map.
rewrite eSub eP /coordinate_basis [in LHS]ffunE.
case: (eqVneq i ord0)=> [->|hi].
- by rewrite !ffunE eqxx scale1r subrr.
by rewrite !ffunE [ord0 == i]eq_sym (negbTE hi) scale0r subr0.
Qed.

Variable E : choiceType.
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Variable mass : R.
Hypothesis hMass : mu setT=mass%:E.
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation sq f := (fun x => (N (f x))^+2).
Local Notation eF F L := (fun x : E => F x-L).

Theorem giusti_10_29_normal_projection_moment (F : E -> H) (L : H) C b :
  0 <= C -> M (eF F L) -> I (sq (eF F L)) b ->
  (forall i : 'I_n, forall j, mass*(L (e (lift ord0 i)) j)^+2 <= C*b) ->
  exists d0, I (sq (eF F (projection L))) d0 /\
    d0 <= 2*(1+(m*k)%:R*C)*b.
Proof.
move=> hC hF hI hP.
have hb := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (N (F x-L))) hI.
rewrite lee_fin in hb.
pose W := L-projection L.
have hN : mass*(N W)^+2 <= (m*k)%:R*(C*b).
  rewrite /W elliptic_hom_norm_square mulr_sumr.
  have hB (i : 'I_m) j : mass*((L-projection L) (e i) j)^+2 <= C*b.
    rewrite giusti_10_29_normal_comparison_column.
    case: (unliftP ord0 i)=> [t ->|->].
    - by rewrite lift_eqF; exact: hP.
    by rewrite eqxx expr0n // mulr0 mulr_ge0.
  have hBulk : (\sum_(i < m) mass*\sum_(j < k) ((L-projection L) (e i) j)^+2) <=
      \sum_(i < m) \sum_(j < k) C*b.
    apply: ler_sum=> i _; rewrite mulr_sumr.
    by apply: ler_sum=> j _; exact: hB.
  apply: le_trans hBulk _.
  by rewrite !sumr_const !card_ord -mulrnA mulr_natl [(k * m)%N]mulnC.
have hBasis := @hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m) d (@coordinate_basisP R k).
have hSep := @finite_norm_metric_separable R H N G _ _ hBasis.
have hConst := @measurable_total_constant R E T mu hm (-W).
have hI0 := @finite_measure_constant_integral R E mu hm mass ((N W)^+2) hMass.
have hI1 : I (sq (fun _ => -W)) (mass*(N W)^+2).
  rewrite mulrC.
  by apply: (measure_integral_graph_equivalent _ hI0)=> x z; rewrite real_total_integrand_graph inner_normN.
have [d0 [[hM0 hd] hdB]] := @giusti_10_25_field_difference_moment R E H dot hH mu hm hSep
  (eF F L) (fun _ => -W) b _ (conj hF hI) (conj hConst hI1).
exists d0; split.
- apply: (measure_integral_graph_equivalent _ hd)=> x z.
  by rewrite !real_total_integrand_graph opprK /W addrA subrK.
apply: le_trans (ler_norm _) (le_trans hdB _).
have h := ler_wpM2l (ler0n R 2) (lerD (lexx b) hN).
have e1 : 2*(b+(m*k)%:R*(C*b)) = 2*(1+(m*k)%:R*C)*b by ring.
by rewrite e1 in h.
Qed.
End BoundaryNormalComparisonProjection.
