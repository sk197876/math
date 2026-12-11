(** Federer (1969), 4.1.30, p. 388:
    recover all three displayed transfer formulas
    from the actual chart data of 3.2.17
    and 3.2.19. Approximate differentials are kept
    on their exact tangent domain, with actual
    chart and composite differentials on the source. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading ExteriorMaps EuclideanLinearJacobian
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  PartialFunctionPrecomposition MeasureUP MeasureRestriction HausdorffMeasure
  MeasureApproximateTangentUP MeasureApproximateDifferentialUP
  MeasureApproximateDifferentialUniqueness MeasureApproximateJacobianUP
  MeasureApproximateJacobian RectifiableDifferentialChartUP
  PartialExteriorNormUP PartialExteriorMapUP PartialExteriorMapSealed
  ApproximateDifferentialExteriorModel PartialExteriorChartTransfer RectifiableExteriorJacobianTransfer
  RectifiableExteriorScaledTransfer.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_chart_transfers]: the three
    transfer displays in 4.1.30, p. 388.
    All chart data are conclusions of the
    preceding actual differential-chart theorem; the final
    current theorem will derive that premise from
    the original rectifiable field. *)
Theorem current_rectifiable_chart_transfers (R:realType) m n nu
    (W:set (R_n R n)) (C:set (R_n R m))
    (f:R_n R m->R_n R n) (G:R_n R n->R_n R nu) w:
  @is_rectifiable_differential_chart_point R m n nu W C f G w->
  exists a,exists D:Hom (R_n R m) (R_n R n),
  exists H:Hom (R_n R m) (R_n R nu),
  exists d:partial_function (R_n R n) (R_n R nu),
  exists hLinear:has_partial_linear_representative d,
    C a /\ f a=w /\ injective D /\
    has_norm_differential (inner_norm (@euclidean_inner_productP R m))
      (inner_norm (@euclidean_inner_productP R n)) setT f a D /\
    has_norm_differential (inner_norm (@euclidean_inner_productP R m))
      (inner_norm (@euclidean_inner_productP R nu)) setT (fun x=>G (f x)) a H /\
    partial_function_precompose D d=partial_function_total H /\
    (forall zeta,partial_function_graph
      (@PartialExteriorMaps.value R (R_n R n) (R_n R nu) m d hLinear)
      (exterior_power_map (hom_as_linear D) m zeta)
      (exterior_power_map (hom_as_linear H) m zeta)) /\
    forall j,partial_function_graph
      (measure_approximate_jacobian
        (measure_restrict (@hausdorff_measure R
          (inner_metric_space (@euclidean_inner_productP R n)) m) W) m m
        (partial_function_source_restrict W (partial_function_total G))) w j->
      euclidean_linear_jacobian m H=j*euclidean_linear_jacobian m D /\
      forall zeta xi,
        exterior_power_map (hom_as_linear D) m zeta=euclidean_linear_jacobian m D*:xi->
        exists z,partial_function_graph
          (@PartialExteriorMaps.value R (R_n R n) (R_n R nu) m d hLinear) xi z /\
          exterior_power_map (hom_as_linear H) m zeta=euclidean_linear_jacobian m D*:z /\
          (euclidean_linear_jacobian m H)^-1*:
            exterior_power_map (hom_as_linear H) m zeta=j^-1*:z.
Proof.
move=>[a [D [H [d [hA [hPoint [hInj [hD [hH [hCone [hApprox hChain]]]]]]]]]]].
pose NX:=inner_norm (@euclidean_inner_productP R n).
pose NY:=inner_norm (@euclidean_inner_productP R nu).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R n).
pose hNY:=inner_norm_real_norm (@euclidean_inner_productP R nu).
pose mu:=measure_restrict (@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R n)) m) W.
have hMu:is_measure mu:=measure_restrict_is_measure
  (@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m) W.
have hLinear:=@measure_approximate_differential_partial_linear_model R (R_n R n)
  (R_n R nu) NX NY hNX hNY mu m
  (partial_function_source_restrict W (partial_function_total G)) w d hMu hApprox.
have hChainValues z:partial_function_graph d (D z) (H z).
  change (partial_function_graph (partial_function_precompose D d) z (H z)).
  by rewrite hChain.
have hGraph:forall v q,partial_function_graph d v q<->exists z,D z=v /\ H z=q.
  move=>v q;split.
  - move=>hValue.
    have[hV _]:=(hApprox.2 v q).1 hValue.
    rewrite hCone in hV;have[z _ hZ]:=hV.
    exists z;split;first exact:hZ.
    have hSame:=partial_function_single_valued (hChainValues z).
    rewrite hZ in hSame;exact:hSame hValue.
  - move=>[z [<- <-]];exact:hChainValues.
exists a,D,H,d,hLinear;split;first exact:hA.
split;first exact:hPoint.
split;first exact:hInj.
split;first exact:hD.
split;first exact:hH.
split;first exact:hChain.
split.
- exact:(@partial_exterior_chart_transfer R (R_n R m) (R_n R n)
    (R_n R nu) m D H d hLinear hChainValues).
- move=>j hJ.
  have[e [hE hNorm]]:=(measure_approximate_jacobian_graph _ _ _ _ _ _).1 hJ.
  have hSame:d=e:=measure_approximate_differential_unique hApprox hE;subst e.
  have[hProduct _]:=@rectifiable_exterior_jacobian_chart_transfer R m n nu
    D H d hLinear j hInj hGraph hNorm.
  split;first exact:hProduct.
  move=>zeta xi hInput.
  have[z [hZ [hImage [_ hNormalized]]]]:=@rectifiable_exterior_scaled_chart_transfer
    R m n nu D H d hLinear j zeta xi hInj hGraph hNorm hInput.
  exists z;by split;last split.
Qed.
