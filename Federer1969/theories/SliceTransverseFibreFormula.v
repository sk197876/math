(** Federer (1969), 4.3.11, p. 449: the Jacobian of the
    fibre chart in 3.2.5, pp. 244–245, cancels the norm in
    the normalized contracted orientation. The source signed
    weight gives the printed scalar multiplicity at the image. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology ring.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates ExteriorGrading FiniteExteriorPowers ExteriorMaps ExteriorMapNormContinuity
  AlternatingForms AlternatingDual AlternatingPairing EuclideanBlockLinearMaps EuclideanLinearMaps
  EuclideanLebesgueDimensions EuclideanLinearJacobian EuclideanDifferentialOrientation EuclideanDifferentialOrientationContinuity
  ExteriorNorm MapSliceBallForm CurrentVectorContraction LipschitzUP
  HausdorffMeasure MeasureUP MeasureSubsetIntegral MeasureIntegralUP
  SummableRealFunctionUP RealSubsetIntegralGraph RealMetricBackground
  SliceTransverseChartArea SliceTransverseChartOrientation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FibreFormula.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n k N : nat.
Local Notation m := (n+k)%N.
Local Notation E a := (R_n R a).
Local Notation I a := (inner_metric_space (@euclidean_inner_productP R a)).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation H := (@hausdorff_measure R (I N) k).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation p := (@euclidean_first_block_map R n k).
Local Notation j := (@euclidean_last_injection_map R n k).
Local Notation Omega := (@map_slice_volume_form R h2 n).
Local Notation top := (e_lambda (@coordinate_basis R k) (ord_tuple k)).
Local Notation C := (@current_vector_contraction R h2 (E N) n k).
Local Notation VN := (@exterior_norm R (euclidean_two_nonzero R) (E N)
  (@euclidean_inner_product R N) (@euclidean_inner_productP R N) k).
Variable A : set (I k).
Variable F : I k->I N.
Variable J : E k->Hom (E m) (E N).
Variable D : E N->Hom (E N) (E n).
Local Notation P w := (hom_comp (J w) j).
Hypotheses (hA : measure_measurable Leb A)
  (hF : @is_metric_lipschitz R (I k) (I N) setT F)
  (hFInj : forall u v, A u -> A v -> F u=F v -> u=v)
  (hD : forall w, A w -> has_norm_differential (NX k) (NX N) setT F w (P w))
  (hJ : forall w, A w -> injective (J w))
  (hDJ : forall w, A w -> hom_comp (D (F w)) (J w)=p).
Variables (rho : E k->R) (s : E k->R) (b : E N->R).
Variable eta : E N->exterior_power (E N) m.
Hypotheses (hRhoOff : forall w, ~A w -> rho w=0)
  (hSign : forall w, A w -> `|s w| = 1)
  (hEta : forall w, A w -> eta (F w)=s w*:euclidean_differential_orientation (J w))
  (hValue : forall w, A w -> rho w=s w*b (F w)).
Local Notation contracted x := (C (eta x) (A_m_dual (hom_as_linear (D x)) Omega)).
Local Notation gamma x := (b x *: ((VN (contracted x))^-1 *: contracted x)).

(** Source for [slice_transverse_fibre_formula]: the literal
    Hausdorff pairing on the chart of the prescribed fibre in
    Federer 4.3.11, p. 449. *)
Theorem slice_transverse_fibre_formula (phi : E N->A_m (E N) R^o k) a :
  is_measure_integral Leb (real_total_integrand
    (fun w=>rho w * pairing (exterior_power_map (hom_as_linear (P w)) k top) (phi (F w)))) a ->
  is_measure_subset_integral H (F @` A) (real_total_integrand (fun x=>pairing (gamma x) (phi x))) a.
Proof.
pose v w := rho w * pairing (exterior_power_map (hom_as_linear (P w)) k top) (phi (F w)).
pose g (x : I N) : real_line_metric R := pairing (gamma x) (phi x).
pose u w := g (F w)*euclidean_linear_jacobian k (P w).
have eU w : A w -> v w=u w.
  move=> hw.
  have eWord : exterior_power_map (hom_as_linear (P w)) k top=euclidean_differential_top_word (P w).
    by rewrite exterior_power_map_e_lambda.
  pose cw := C (s w*:euclidean_differential_orientation (J w))
    (A_m_dual (hom_as_linear (D (F w))) Omega).
  pose vn := (VN cw)^-1*:cw.
  pose wd := euclidean_differential_top_word (P w).
  pose a0 := euclidean_linear_jacobian k (P w).
  have eN : a0*:vn=s w*:wd.
    exact: (@slice_transverse_chart_orientation R h2 N n k (J w) (D (F w))
      (@hDJ w hw) (s w) (@hJ w hw) (@hSign w hw)).
  have eV : a0*:(b (F w)*:vn)=(s w*b (F w))*:wd.
    transitivity ((b (F w)*a0)*:vn).
    - by rewrite scalerA [a0*b (F w)]mulrC.
    transitivity (b (F w)*:(a0*:vn)); first by rewrite scalerA.
    by rewrite eN scalerA [b (F w)*s w]mulrC.
  have eA : a0*pairing (b (F w)*:vn) (phi (F w)) =
      (s w*b (F w))*pairing wd (phi (F w)).
    have pairZ (c:R) (u0:exterior_power (E N) k) :
        pairing (c*:u0) (phi (F w))=c*pairing u0 (phi (F w)).
      exact: (@bilZl R (exterior_power (E N) k) (A_m (E N) R^o k) R^o
        (@pairing R (E N) R^o k) (@pairing_bilinear R (E N) R^o k) c u0 (phi (F w))).
    exact: (etrans (esym (pairZ a0 (b (F w)*:vn)))
      (etrans (congr1 (fun xi=>pairing xi (phi (F w))) eV) (pairZ (s w*b (F w)) wd))).
  rewrite /v /u /g (@hEta w hw) (@hValue w hw) eWord.
  exact: (etrans (esym eA) (mulrC a0 (pairing (b (F w)*:vn) (phi (F w))))).
have hVOff w : ~A w -> v w=0 by move=> hw; rewrite /v hRhoOff // mul0r.
move=> hI.
apply: (@slice_transverse_chart_area R k N F A (fun w=>P w) hF hA hFInj hD g a).1.
exact: (@real_subset_integral_total R (I k) Leb A u v a eU hVOff).2 hI.
Qed.
End FibreFormula.
