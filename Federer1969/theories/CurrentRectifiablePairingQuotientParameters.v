(** Federer (1969), 4.1.30, p. 388:
    the scalar auxiliary on the original
    carrier agrees almost everywhere in each
    compact parameter chart with the actual
    top-degree auxiliary of 4.1.25. Every
    chart and density witness comes from
    the earlier original reduction. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureApproximateJacobianChart
  ModuleQuotient Hom RealNormUP NormMetric
  NormDifferentialUP NormDifferentialDirectional NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading ExteriorMaps AlternatingForms
  SmoothCompactSet CompactSummableMultivectors CompactSummableMultivectorAmbient
  LipschitzUP LipschitzBasic MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction HausdorffMeasure EuclideanLebesgueDimensions
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  MeasureApproximateDifferentialUP MeasureApproximateDifferentialUniqueness
  PartialLinearChartGraph RectifiableCompactChartsUP RectifiableCompactChartLaws
  RectifiableDifferentialChartUP RectifiableChartDensityDifferential
  EuclideanChartAlmostPullback RectifiableChartDensityUP
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus
  CurrentRectifiablePairingQuotientUP CurrentRectifiablePairingQuotientSealed
  CurrentRectifiablePairingQuotientDomain CurrentRectifiablePairingQuotientChart
  CurrentAreaPairingQuotientTestSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_pairing_quotient_parameters_almost]:
    the three transfer displays in the
    compact-chart proof of 4.1.30, p. 388,
    identify the actual scalar integrands. No
    differential or density equation is an
    extra premise on the original map. *)
Theorem current_rectifiable_pairing_quotient_parameters_almost
    (R:realType) (h2:(1+1:R)!=0) m n nu (lambda:R)
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (C:set (R_n R m)) (psi:R_n R m->R_n R n)
    (F:R_n R n->R_n R nu)
    (k:R_n R nu->A_m (R_n R nu) R^o m) (b:R)
    (zeta:@compact_summable_multivector_space R h2 m m
      (fun _:R_n R m=>True)
      (fun (a:R_n R m) (_:True)=>norm_full_domain_interior
        (inner_norm (@euclidean_inner_productP R m)) a)):
  1<lambda->@is_current_rectifiable_field R h2 n m U K xi->
  @is_uniform_compact_rectifiable_chart R m n lambda C psi->
  psi @` C `<=` current_rectifiable_field_locus xi->
  @is_metric_lipschitz R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) setT F->
  @is_rectifiable_chart_density R h2 m n lambda
    (current_rectifiable_field_locus xi) C psi xi b zeta->
  measure_almost_everywhere_on (@euclidean_lebesgue_measure R m) C
    (partial_function_agreement
      (partial_function_precompose psi (@CurrentRectifiablePairingQuotient.value
        R n nu m (current_rectifiable_field_locus xi) F xi k))
      (@CurrentAreaPairingQuotientTest.value R m nu (fun a=>F (psi a))
        (@compact_summable_multivector_ambient_value R h2 m m
          (fun _:R_n R m=>True)
          (fun (a:R_n R m) (_:True)=>norm_full_domain_interior
            (inner_norm (@euclidean_inner_productP R m)) a) zeta) k)).
Proof.
move=>hLambda hXi hChart hCW hLip hZeta.
pose X:=R_n R m.
pose Y:=R_n R n.
pose Z:=R_n R nu.
pose W:=current_rectifiable_field_locus xi.
pose H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hH:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose L:=@euclidean_lebesgue_measure R m.
pose hL:=euclidean_lebesgue_is_measure R m.
pose raw:=@compact_summable_multivector_ambient_value R h2 m m
  (fun _:X=>True) (fun (a:X) (_:True)=>norm_full_domain_interior
    (inner_norm (@euclidean_inner_productP R m)) a) zeta.
pose q:=@CurrentRectifiablePairingQuotient.value R n nu m W F xi k.
have[Lip [hPositive hBound]]:=hLip.
have hOnU:@is_metric_lipschitz R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) U F.
  exists Lip;split;first exact:hPositive.
  exact:(@metric_lipschitz_bound_restrict R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) setT U F Lip
    (fun _ _=>Logic.I) hBound).
have hLocal:=metric_lipschitz_is_local hOnU.
have hDomain:=@current_rectifiable_pairing_quotient_conull_domain R h2 n nu m
  U hU K xi F k hXi hLocal.
have hDomainOn:measure_almost_everywhere_on H (psi @` C) (partial_function_domain q).
  apply:(measure_null_subset hH _ hDomain).
  by move=>y [_ hNot];exact:hNot.
have hParameters:=euclidean_chart_almost_pullback
  (uniform_compact_chart_bilipschitz hChart) hDomainOn.
have hChartPoints:=@rectifiable_chart_density_differential R m n nu lambda W C psi F
  hLambda hChart hCW (@current_rectifiable_locus_measurable R h2 n m U K xi hXi)
  (current_rectifiable_field_rectifiable hXi).2 hLip.
have hChartParameters:=euclidean_chart_almost_pullback
  (uniform_compact_chart_bilipschitz hChart) hChartPoints.
have hBoth:=measure_almost_everywhere_and hL
  ((measure_almost_everywhere_on_implication _ _ _).1 hParameters)
  (measure_almost_everywhere_and hL
    ((measure_almost_everywhere_on_implication _ _ _).1 hChartParameters)
    ((measure_almost_everywhere_on_implication _ _ _).1
      (rectifiable_chart_density_transfer hZeta))).
apply:(measure_almost_everywhere_on_implication _ _ _).2.
apply:(measure_almost_everywhere_mono hL _ hBoth)=>a [hDomainA [hChartA hDensityA]] hA.
have[t hQ]:=hDomainA hA.
have[a0 [D [DF [d [hA0 [hPoint [hInjective [hPsi [hComposite [hCone [hApprox hChain]]]]]]]]]]]:=
  (hChartA hA).2.
have hSameA:a0=a:=uniform_compact_chart_injective hChart hA0 hA hPoint.
rewrite hSameA in hPsi hComposite.
have[D0 [hPsi0 [_ [_ [hInput _]]]]]:=hDensityA hA.
have hSameD:D0=D:=@norm_differential_unique R X Y
  (inner_norm (@euclidean_inner_productP R m))
  (inner_norm (@euclidean_inner_productP R n))
  (inner_norm_real_norm (@euclidean_inner_productP R m))
  (inner_norm_real_norm (@euclidean_inner_productP R n))
  setT psi a D0 D hPsi0 hPsi.
rewrite hSameD in hInput.
have[hOutside|[d0 [hLinear [j [z [hWX [hApprox0 [hNorm _]]]]]]]]:=
  (@CurrentRectifiablePairingQuotient.laws R n nu m W F xi k (psi a) t).1 hQ.
- exfalso;apply:hOutside.1;apply:hCW;by exists a.
- have hSamePartial:d0=d:=measure_approximate_differential_unique hApprox0 hApprox.
  subst d0.
  have hDom:=measure_approximate_differential_specification_domain hApprox.
  rewrite hCone in hDom.
  have hGraph:=partial_linear_chart_graph hDom hChain.
  have hEquivalent:=@current_rectifiable_pairing_quotient_chart_graph
    R m n nu W psi F xi raw k a D DF d hLinear j hWX hInjective
    hComposite hApprox hGraph hNorm hInput t.
  exists t;split;first exact:hQ.
  exact:hEquivalent.1 hQ.
Qed.
