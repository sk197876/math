(** Federer (1969), 4.3.11, p. 449: the contracted orientation on
    a transverse chart is the ordinary vertical orientation. The
    Jacobian of the vertical chart removes the normalization in the
    Hausdorff integrand, by 1.6.5, pp. 25–26, and 1.7.6, pp. 32–34. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals ring.
From Federer Require Import Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm FiniteCoordinates TensorUP AlgebraUP ExteriorGrading GradedComponents
  ExteriorHomogeneousProducts ExteriorMaps ExteriorMapScaling
  ExteriorMapNormContinuity
  AlternatingForms AlternatingDual DifferentialFormPullbackLaws InteriorNaturality LeftInterior FiniteExteriorPowers
  CurrentVectorContraction EuclideanBlockLinearMaps EuclideanLinearMaps EuclideanLinearJacobian EuclideanCartesianLinear
  EuclideanDifferentialOrientation EuclideanDifferentialOrientationContinuity
  InnerUnitNormalization ExteriorNorm MapSliceBallForm SliceTransverseCoordinateOrientation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ChartOrientation.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N n k : nat.
Local Notation m := (n+k)%N.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation Z := (R_n R N).
Local Notation W := (R_n R k).
Local Notation p := (@euclidean_first_block_map R n k).
Local Notation i := (@euclidean_last_injection_map R n k).
Local Notation omega := (@map_slice_volume_form R h2 n).
Local Notation Nrm d := (@exterior_norm R (euclidean_two_nonzero R) Z
  (@euclidean_inner_product R N) (@euclidean_inner_productP R N) d).
Variable J : Hom X Z.
Variable D : Hom Z Y.
Hypothesis hDJ : hom_comp D J=p.
Local Notation P := (hom_comp J i).
Local Notation v := (euclidean_differential_top_word P).
Local Notation word := (euclidean_differential_top_word J).
Local Notation C := (@current_vector_contraction R h2 Z n k).
Local Notation phi := (A_m_dual (hom_as_linear D) omega).

(** Source for [slice_transverse_chart_contracted_word]: the
    transverse covector in Federer 4.3.11, p. 449, pulled back by
    the chart differential, is the first-block volume covector. *)
Lemma slice_transverse_chart_contracted_word : C word phi=v.
Proof.
have hOmega : A_m_dual (hom_as_linear J) phi=A_m_dual (hom_as_linear p) omega.
  by rewrite -original_linear_pullback_composition hDJ.
pose a := e_lambda (@coordinate_basis R m) (ord_tuple m).
have eWord : exterior_power_map (hom_as_linear J) m a=word.
  by rewrite /a exterior_power_map_e_lambda.
have eP : exterior_power_map (linear_comp (hom_as_linear J) (hom_as_linear i)) k
    (e_lambda (@coordinate_basis R k) (ord_tuple k))=v.
  rewrite -[RHS](@exterior_power_map_e_lambda R _ _ _ (hom_as_linear P)).
  by apply: exterior_power_map_ext=> x.
have hNaturality := @left_interior_natural R h2 X Z (hom_as_linear J) n m
  (leq_addr k n) a phi.
have h := congr1 (fun z=>exterior_reindex (addKn n k) z) hNaturality.
have eLeft : exterior_reindex (addKn n k)
    (exterior_power_map (hom_as_linear J) (m-n)
      (left_interior h2 (leq_addr k n) a (A_m_dual (hom_as_linear J) phi))) =
    exterior_power_map (hom_as_linear J) k
      (@current_vector_contraction R h2 X n k a (A_m_dual (hom_as_linear J) phi)).
  apply: val_inj.
  change (component_val (exterior_reindex (addKn n k)
      (exterior_power_map (hom_as_linear J) (m-n)
        (left_interior h2 (leq_addr k n) a (A_m_dual (hom_as_linear J) phi)))) =
    exterior_algebra_map (hom_as_linear J) (component_val
      (@current_vector_contraction R h2 X n k a (A_m_dual (hom_as_linear J) phi)))).
  by rewrite /current_vector_contraction !exterior_reindexE.
rewrite eLeft eWord hOmega (slice_transverse_coordinate_orientation h2 n k)
  exterior_power_map_composition eP in h.
exact: esym h.
Qed.

(** Source for [slice_transverse_chart_orientation]: the normalized
    contracted vector printed in Federer 4.3.11, p. 449, multiplied
    by the fibre area Jacobian of 3.2.3(1), pp. 243–244. The sign
    records the orientation of the top-dimensional chart current. *)
Theorem slice_transverse_chart_orientation (s : R) : injective J -> `|s| = 1 ->
  let xi := s *: euclidean_differential_orientation J in
  euclidean_linear_jacobian k P *: ((Nrm k (C xi phi))^-1 *: C xi phi)=s *: v.
Proof.
move=> hJ hs xi.
have hI : injective i := can_inj (@euclidean_last_block_injectionK R n k).
have hP : injective P.
  move=> w a; change (J (i w)=J (i a) -> w=a).
  move=> e; exact: (@hI w a (@hJ (i w) (i a) e)).
pose b := euclidean_linear_jacobian m J.
pose c := euclidean_linear_jacobian k P.
have hb : 0<b := (euclidean_linear_jacobian_top_positive J).2 hJ.
have hc : 0<c := (euclidean_linear_jacobian_top_positive P).2 hP.
have hb0 := lt0r_neq0 hb.
have hc0 := lt0r_neq0 hc.
have hNormJ : Nrm m word=b by rewrite /b euclidean_linear_jacobian_top_word.
have hNormP : Nrm k v=c by rewrite /c euclidean_linear_jacobian_top_word.
have eXi : xi=(s*b^-1)*:word.
  rewrite /xi /euclidean_differential_orientation /inner_unit_normalization scalerA.
  change ((s*(Nrm m word)^-1)*:word=(s*b^-1)*:word).
  by rewrite hNormJ.
have eC : C xi phi=(s*b^-1)*:v.
  rewrite eXi (bilZl (@current_vector_contraction_bilinear R h2 Z n k)).
  by rewrite slice_transverse_chart_contracted_word.
have eNorm : Nrm k (C xi phi)=c*b^-1.
  have hbInv : 0<=b^-1 by rewrite invr_ge0 (ltW hb).
  by rewrite eC exterior_norm_scale normrM hs mul1r (ger0_norm hbInv) hNormP mulrC.
rewrite eNorm eC !scalerA.
have e : c*((c*b^-1)^-1*(s*b^-1))=s.
  by field; rewrite hb0 hc0.
by rewrite -mulrA e.
Qed.
End ChartOrientation.
