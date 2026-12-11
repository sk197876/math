(** Federer (1969), 4.1.30, p. 388:
    prove existence of the independent scalar coarea
    auxiliary from the preceding unnormalised exterior
    coefficient and actual intrinsic Jacobian. Pairing
    and source-dependent postcomposition are used only
    to establish existence, then hidden by a seal. *)
From mathcomp Require Import boolp all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  ExteriorGrading AlternatingForms AlternatingPairing ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionBasic PartialFunctionPair PartialFunctionSourceRestriction
  PartialFunctionSourcePostcomposition PartialZeroExtension
  MeasureUP MeasureRestriction HausdorffMeasure
  MeasureApproximateDifferentialUniqueness MeasureApproximateJacobianUP MeasureApproximateJacobian
  CurrentRectifiableDifferentialImageUP CurrentRectifiableDifferentialImageSealed
  CurrentRectifiablePairingQuotientUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_pairing_quotient_exists]: the
    scalar weighted-coarea auxiliary in 4.1.30,
    p. 388, exists before it is
    selected. No extension of an undefined differential
    is introduced. Critical scalar zero is confined
    to this auxiliary graph. *)
Theorem current_rectifiable_pairing_quotient_exists (R:realType) n nu m
    (W:set (R_n R n)) (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (k:R_n R nu->A_m (R_n R nu) R^o m):
  exists q:partial_function (R_n R n) (extended_real_line R),
    @is_current_rectifiable_pairing_quotient R n nu m W G xi k q.
Proof.
pose a:=@CurrentRectifiableDifferentialImage.value R n nu m W G xi.
pose jac:=measure_approximate_jacobian
  (measure_restrict (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m) W) m m
  (partial_function_source_restrict W (partial_function_total G)).
pose j0:=partial_function_zero_extension (0:R) W jac.
pose q:=partial_function_source_postcompose (partial_function_pair a j0)
  (fun x p=>((p.2)^-1*pairing p.1 (k (G x)))%:E:extended_real_line R).
exists q=>x t;split.
- move=>[[z j] [[hZ hJ0] hValue]].
  case:(pselect (W x))=>hWX.
  + have hJac:partial_function_graph jac x j.
      exact:(partial_function_zero_extension_on _ _ _ hWX).1 hJ0.
    have[hOutside|[d [hLinear [_ [hApprox hExterior]]]]]:=
      (@CurrentRectifiableDifferentialImage.laws R n nu m W G xi x z).1 hZ.
    * exfalso;exact:hOutside.1 hWX.
    * have[e [hE hNorm]]:=(measure_approximate_jacobian_graph _ _ _ _ _ _).1 hJac.
      have hSame:d=e:=measure_approximate_differential_unique hApprox hE.
      rewrite -hSame in hNorm.
      right;exists d,hLinear,j,z;split;first exact:hWX.
      split;first exact:hApprox.
      split;first exact:hNorm.
      by split.
  + have hZero:j=0:=(partial_function_zero_extension_off _ _ _ hWX).1 hJ0.
    left;split;first exact:hWX.
    change ((j^-1*pairing z (k (G x)))%:E=t) in hValue.
    rewrite hZero invr0 mul0r in hValue;exact:esym hValue.
- move=>[[hWX hZero]|[d [hLinear [j [z [hWX [hApprox [hNorm [hExterior hValue]]]]]]]]].
  + exists (0,0);split.
    * split.
      -- apply:(@CurrentRectifiableDifferentialImage.laws R n nu m W G xi x 0).2.
         left;by split.
      -- apply:(partial_function_zero_extension_off _ _ _ hWX).2;reflexivity.
    * change (((0:R)^-1*pairing 0 (k (G x)))%:E=t).
      by rewrite invr0 mul0r hZero.
  + exists (z,j);split;last exact:hValue.
    split.
    * apply:(@CurrentRectifiableDifferentialImage.laws R n nu m W G xi x z).2.
      right;exists d,hLinear;split;first exact:hWX.
      by split.
    * apply:(partial_function_zero_extension_on _ _ _ hWX).2.
      apply:(measure_approximate_jacobian_graph _ _ _ _ _ _).2.
      exists d;by split.
Qed.
