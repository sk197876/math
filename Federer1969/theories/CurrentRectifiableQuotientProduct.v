(** Federer (1969), 4.1.30, p. 388:
    the scalar quotient times the actual
    intrinsic Jacobian recovers the original
    unnormalised action integrand. Critical exterior
    images vanish by the preceding chart
    transfer. The normalized vector summand
    keeps its original nonzero-Jacobian domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import AssociatedSubspace ModuleQuotient Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness ExteriorGrading
  AlternatingForms AlternatingPairing PairingLinear
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  PartialFunctionExtensionUP PartialExteriorMapUP PartialExteriorMapSealed
  MeasureUP MeasureRestriction HausdorffMeasure MeasureApproximateTangentUP
  MeasureApproximateDifferentialUniqueness MeasureApproximateJacobian
  RectifiableDifferentialChartUP CurrentRectifiableCriticalExterior
  CurrentRectifiableDifferentialImageUP CurrentRectifiableDifferentialImageSealed
  CurrentRectifiablePairingQuotientUP CurrentRectifiablePairingQuotientSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_quotient_times_jacobian]: the
    scalar multiplication in the original
    weighted-coarea proof of 4.1.30, p. 388.
    Its zero-Jacobian case is proved rather
    than cancelled. The auxiliary real representative
    preserves every original quotient value. *)
Theorem current_rectifiable_quotient_times_jacobian
    (R:realType) (h2:(1+1:R)!=0) m n nu
    (W:set (R_n R n)) (C:set (R_n R m))
    (psi:R_n R m->R_n R n) (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (k:R_n R nu->A_m (R_n R nu) R^o m)
    (r:R_n R n->R) w j (z:exterior_power (R_n R nu) m):
  W w->
  @is_rectifiable_differential_chart_point R m n nu W C psi G w->
  simple (xi w)->
  measure_approximate_tangent_cone
    (inner_norm_real_norm (@euclidean_inner_productP R n))
    (measure_restrict (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m) W) m w=
      [set v|FedererSimple.T (xi w) v]->
  is_partial_function_total_extension
    (@CurrentRectifiablePairingQuotient.value R n nu m W G xi k)
    (fun x=>(r x)%:E)->
  partial_function_graph (@CurrentRectifiableDifferentialImage.value R n nu m W G xi) w z->
  partial_function_graph (measure_approximate_jacobian
    (measure_restrict (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m) W) m m
    (partial_function_source_restrict W (partial_function_total G))) w j->
  r w*j=pairing z (k (G w)).
Proof.
move=>hW hChart hSimple hAssociated hExtension hZ hJ.
have[hOutside|[d [hLinear [_ [hApprox hExterior]]]]]:=
  (@CurrentRectifiableDifferentialImage.laws R n nu m W G xi w z).1 hZ.
- exfalso;exact:hOutside.1 hW.
- have[e [hE hNorm]]:=(measure_approximate_jacobian_graph _ _ _ _ _ _).1 hJ.
  have hSame:d=e:=measure_approximate_differential_unique hApprox hE.
  rewrite -hSame in hNorm.
  have hQ:partial_function_graph (@CurrentRectifiablePairingQuotient.value
      R n nu m W G xi k) w (j^-1*pairing z (k (G w)))%:E.
    apply:(@CurrentRectifiablePairingQuotient.laws R n nu m W G xi k w _).2.
    right;exists d,hLinear,j,z;split;first exact:hW.
    split;first exact:hApprox.
    split;first exact:hNorm.
    by split.
  have hR:r w=j^-1*pairing z (k (G w)):=EFin_inj (hExtension w _ hQ).
  case:(eqVneq j 0)=>hZero.
  + rewrite hZero in hNorm.
    have hZeroValue:=@current_rectifiable_critical_exterior_zero R h2 m n nu W C psi G xi
      w d hLinear z hChart hSimple hAssociated hApprox hNorm hExterior.
    by rewrite hZero mulr0 hZeroValue -pairing_leftE linear0.
  + by rewrite hR mulrAC (mulVf hZero) mul1r.
Qed.
