(** Federer (1969), 4.1.30, p. 388:
    each scalar coarea auxiliary is bounded
    by the original density length times
    the target covector comass. The displayed
    chart transfers give exact normalized length;
    critical scalar zero needs no inverse
    Jacobian lower bound. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import AssociatedSubspace ModuleQuotient Bilinear RealNormUP RealFunctionalNormUP Hom
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness ExteriorGrading AlternatingForms AlternatingPairing
  CurrentCoefficientNorms CurrentDualNorm PartialFunctionUP PartialFunctionBasic
  RectifiableDifferentialChartUP MeasureUP MeasureRestriction HausdorffMeasure
  MeasureApproximateTangentUP
  CurrentRectifiableNormalisedImageUP CurrentRectifiableNormalisedImageSealed
  CurrentRectifiableNormalisedImageMass CurrentRectifiablePairingQuotientUP
  CurrentRectifiablePairingQuotientSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_pairing_quotient_chart_bound]:
    the original density length in the
    last display of 4.1.30, p. 388,
    controls the scalar weighted-coarea integrand.
    The actual original chart and tangent
    are retained; degree zero uses the
    preceding absolute-scalar mass convention. *)
Theorem current_rectifiable_pairing_quotient_chart_bound
    (R:realType) (h2:(1+1:R)!=0) m n nu
    (W:set (R_n R n)) (C:set (R_n R m))
    (psi:R_n R m->R_n R n) (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (k:R_n R nu->A_m (R_n R nu) R^o m) w t:
  W w->
  @is_rectifiable_differential_chart_point R m n nu W C psi G w->
  simple (xi w)->
  measure_approximate_tangent_cone
    (inner_norm_real_norm (@euclidean_inner_productP R n))
    (measure_restrict (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m) W) m w=
      [set v|FedererSimple.T (xi w) v]->
  partial_function_graph (@CurrentRectifiablePairingQuotient.value
    R n nu m W G xi k) w t->
  exists r:R,t=r%:E /\ `|r|<=
    @current_vector_mass R h2 n m (xi w)*
      @current_form_comass R h2 nu m (k (G w)).
Proof.
move=>hW hChart hSimple hAssociated hQ.
have[hOutside|[d [hLinear [j [z [_ [hApprox [hNorm [hExterior hValue]]]]]]]]]:=
  (@CurrentRectifiablePairingQuotient.laws R n nu m W G xi k w t).1 hQ.
- exfalso;exact:hOutside.1 hW.
- pose r:=j^-1*pairing z (k (G w)).
  exists r;split;first exact:esym hValue.
  case:(eqVneq j 0)=>hJ.
  + rewrite /r hJ invr0 mul0r normr0.
    exact:mulr_ge0
      (real_seminorm_nonnegative (@current_vector_mass_real_norm R h2 n m).1 (xi w))
      (real_seminorm_nonnegative (@current_form_comass_real_norm R h2 nu m).1 (k (G w))).
  + pose v:=j^-1*:z.
    have hU:partial_function_graph (@CurrentRectifiableNormalisedImage.value
        R n nu m W G xi) w v.
      apply:(@CurrentRectifiableNormalisedImage.laws R n nu m W G xi w v).2.
      right;exists d,hLinear,j,z;split;first exact:hW.
      split;first exact:hApprox.
      split;first exact:hNorm.
      split;first exact:hJ.
      by split.
    have hMass:=@current_rectifiable_normalised_chart_mass R h2 m n nu W C
      psi G xi w v hW hChart hSimple hAssociated hU.
    have hPair : `|pairing v (k (G w))| <=
        @current_vector_mass R h2 nu m v * @current_form_comass R h2 nu m (k (G w)) :=
      real_functional_norm_bound (@current_mass_pairing_norm R h2 nu m v) (k (G w)).
    rewrite hMass /v (Bilinear.bilZl (@pairing_bilinear R (R_n R nu) R^o m)) in hPair.
    exact:hPair.
Qed.
