(** Federer (1969), 4.1.30, p. 388:
    the scalar weighted-coarea auxiliary has a
    conull source domain, including genuine zero-Jacobian
    points. The already proved unnormalised coefficient
    and the exact original 3.2.22 image law
    supply all differential and norm witnesses. *)
From mathcomp Require Import boolp all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingForms AlternatingPairing SmoothCompactSet
  LipschitzUP PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction HausdorffMeasure
  MeasureApproximateDifferentialUniqueness RectifiableCoareaUP
  CurrentRectifiableFieldUP CurrentRectifiableCoarea
  CurrentRectifiableDifferentialImageUP CurrentRectifiableDifferentialImageSealed
  CurrentRectifiableDifferentialImageDomain CurrentRectifiablePairingQuotientUP
  CurrentRectifiablePairingQuotientSealed CurrentRectifiablePairingQuotientLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_pairing_quotient_conull_domain]: the
    scalar auxiliary used in the proof of
    4.1.30, p. 388, is genuinely
    defined almost everywhere under the original field
    and local-map hypotheses. The target coefficient
    field is arbitrary for this domain assertion. *)
Theorem current_rectifiable_pairing_quotient_conull_domain (R:realType)
    (h2:(1+1:R)!=0) n nu m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (G:R_n R n->R_n R nu)
    (k:R_n R nu->A_m (R_n R nu) R^o m):
  @is_current_rectifiable_field R h2 n m U K xi->
  @is_locally_metric_lipschitz R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R nu))) U G->
  measure_almost_everywhere
    (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m)
    (partial_function_domain (@CurrentRectifiablePairingQuotient.value R n nu m
      (current_rectifiable_field_locus xi) G xi k)).
Proof.
move=>hXi hLocal.
pose W:=current_rectifiable_field_locus xi.
pose H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hH:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose a:=@CurrentRectifiableDifferentialImage.value R n nu m W G xi.
pose q:=@CurrentRectifiablePairingQuotient.value R n nu m W G xi k.
have hAPoints:=@current_rectifiable_differential_image_conull_domain R h2 n nu m
  U hU K xi G hXi hLocal.
have hCoarea:=@current_rectifiable_original_coarea R h2 n nu m U hU K xi G hXi hLocal.
have hImage:=rectifiable_coarea_image_law hCoarea.
apply:(measure_almost_everywhere_mono hH _ (measure_almost_everywhere_and hH
  hAPoints ((measure_almost_everywhere_on_implication _ _ _).1 hImage)))=>x [hA hI].
case:(pselect (W x))=>hWX.
- have[z hZ]:=hA.
  have[hOutside|[d [hLinear [_ [hApprox hExterior]]]]]:=
    (@CurrentRectifiableDifferentialImage.laws R n nu m W G xi x z).1 hZ.
  + exfalso;exact:hOutside.1 hWX.
  + have[y [e [j [_ [hE [hNorm _]]]]]]:=hI hWX.
    have hSame:d=e:=measure_approximate_differential_unique hApprox hE.
    rewrite -hSame in hNorm.
    exists (j^-1*pairing z (k (G x)))%:E.
    apply:(@CurrentRectifiablePairingQuotient.laws R n nu m W G xi k x _).2.
    right;exists d,hLinear,j,z;split;first exact:hWX.
    split;first exact:hApprox.
    split;first exact:hNorm.
    by split.
- exists 0%E;exact:(@current_rectifiable_pairing_quotient_outside R n nu m W G xi k x hWX).
Qed.
