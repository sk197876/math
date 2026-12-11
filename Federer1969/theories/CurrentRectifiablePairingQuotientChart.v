(** Federer (1969), 4.1.30, p. 388:
    the three printed chart-transfer displays
    identify the scalar coarea auxiliary with
    the preceding top-degree area auxiliary of
    4.1.25. The positive chart Jacobian cancels;
    the image Jacobian may be zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness
  RealNormUP NormDifferentialUP ExteriorGrading ExteriorMaps
  AlternatingForms AlternatingPairing EuclideanLinearJacobian
  MeasureUP MeasureRestriction HausdorffMeasure
  MeasureApproximateDifferentialUP PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction PartialExteriorNormUP
  PartialExteriorMapUP PartialExteriorMapSealed
  RectifiableExteriorScaledTransfer CurrentAreaPairingQuotientUP
  CurrentAreaPairingQuotientTestSealed CurrentAreaPairingQuotientTestLaws
  CurrentRectifiablePairingQuotientUP CurrentRectifiablePairingQuotientSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_pairing_quotient_chart_graph]:
    the scalar form of all three
    transfer displays in 4.1.30, p. 388.
    It keeps the actual approximate differential
    and genuine composite differential. Scalar critical
    zero belongs only to the auxiliary; no
    normalized vector value at zero Jacobian
    is asserted. *)
Theorem current_rectifiable_pairing_quotient_chart_graph
    (R:realType) m n nu
    (W:set (R_n R n)) (psi:R_n R m->R_n R n)
    (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (zeta:R_n R m->exterior_power (R_n R m) m)
    (k:R_n R nu->A_m (R_n R nu) R^o m)
    (a:R_n R m)
    (D:Hom (R_n R m) (R_n R n))
    (H:Hom (R_n R m) (R_n R nu))
    (d:partial_function (R_n R n) (R_n R nu))
    (hLinear:has_partial_linear_representative d) (j:R):
  W (psi a)->injective D->
  has_norm_differential (inner_norm (@euclidean_inner_productP R m))
    (inner_norm (@euclidean_inner_productP R nu)) setT
    (fun b=>G (psi b)) a H->
  is_measure_approximate_differential
    (inner_norm (@euclidean_inner_productP R nu))
    (inner_norm_real_norm (@euclidean_inner_productP R n))
    (measure_restrict (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m) W) m
    (partial_function_source_restrict W (partial_function_total G)) (psi a) d->
  (forall v w,partial_function_graph d v w<->exists b,D b=v /\ H b=w)->
  is_partial_exterior_norm m d j->
  exterior_power_map (hom_as_linear D) m (zeta a)=
    euclidean_linear_jacobian m D*:xi (psi a)->
  forall t,
  partial_function_graph (@CurrentRectifiablePairingQuotient.value
    R n nu m W G xi k) (psi a) t<->
  partial_function_graph (@CurrentAreaPairingQuotientTest.value
    R m nu (fun b=>G (psi b)) zeta k) a t.
Proof.
move=>hW hInjective hComposite hApprox hChain hNorm hInput.
have[z [hZ [_ [_ hNormalized]]]]:=@rectifiable_exterior_scaled_chart_transfer
  R m n nu D H d hLinear j (zeta a) (xi (psi a))
  hInjective hChain hNorm hInput.
pose r:=(j^-1*pairing z (k (G (psi a))))%:E.
have hSource:partial_function_graph (@CurrentRectifiablePairingQuotient.value
    R n nu m W G xi k) (psi a) r.
  apply:(@CurrentRectifiablePairingQuotient.laws R n nu m W G xi k (psi a) r).2.
  right;exists d,hLinear,j,z;split;first exact:hW.
  split;first exact:hApprox.
  split;first exact:hNorm.
  by split.
have hScalar:(euclidean_linear_jacobian m H)^-1*
    pairing (exterior_power_map (hom_as_linear H) m (zeta a))
      (k (G (psi a)))=j^-1*pairing z (k (G (psi a))).
  have hPair:=congr1 (fun v=>pairing v (k (G (psi a)))) hNormalized.
  by rewrite !(Bilinear.bilZl (@pairing_bilinear R (R_n R nu) R^o m)) in hPair.
have hParameter:partial_function_graph (@CurrentAreaPairingQuotientTest.value
    R m nu (fun b=>G (psi b)) zeta k) a r.
  have hValue:=@current_area_pairing_quotient_test_at_differential
    R m nu (fun b=>G (psi b)) zeta k a H hComposite.
  rewrite /current_area_pairing_quotient_coefficient hScalar in hValue.
  exact:hValue.
move=>t;split=>hValue.
- have hSame:r=t:=partial_function_single_valued hSource hValue.
  by rewrite -hSame.
- have hSame:r=t:=partial_function_single_valued hParameter hValue.
  by rewrite -hSame.
Qed.
