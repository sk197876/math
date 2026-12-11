(** Federer (1969), 4.1.30, p. 388:
    the scalar auxiliary for an actual
    target test is Hausdorff measurable on
    the original carrier. Compact injective charts,
    the three printed transfer displays and
    the earlier area theorem provide the proof.
    A global map is internal auxiliary data. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology NormDifferentialUP
  ModuleQuotient Hom RealNormUP NormMetric
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading AlternatingForms
  CurrentSpaces SmoothCompactSet LipschitzUP LipschitzBasic
  MetricLipschitzComposition CurrentLipschitzGlobalPlateau
  CompactSummableMultivectors CompactSummableMultivectorAmbient
  PartialFunctionUP PartialFunctionBasic MeasureUP MeasureAlmostUP
  MeasurableFunctionUP SummableRealFunctionUP HausdorffMeasure
  EuclideanLebesgueDimensions RectifiableCompactChartsUP RectifiableCompactCharts
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus
  RectifiableChartDensityUP RectifiableChartDensitySealed
  RectifiableChartMeasurableDescent CurrentAreaPairingQuotientTestSealed
  CurrentAreaPairingQuotientTestSummable
  CurrentRectifiablePairingQuotientSealed CurrentRectifiablePairingQuotientLaws
  CurrentRectifiablePairingQuotientDomain
  CurrentRectifiablePairingQuotientMapAgreement
  CurrentRectifiablePairingQuotientParameters.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_pairing_quotient_test_measurable]:
    measurability required by the weighted-coarea proof
    of 4.1.30, p. 388, derived
    from its original real field and
    locally Lipschitz map. No normality, integer
    coefficient, global Lipschitz bound or measurable
    differential is an added premise. *)
Theorem current_rectifiable_pairing_quotient_test_measurable
    (R:realType) (h2:(1+1:R)!=0) n nu m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (G:R_n R n->R_n R nu)
    (phi:@current_test_space R h2 nu (fun _:R_n R nu=>True)
      (fun (y:R_n R nu) (_:True)=>norm_full_domain_interior
        (inner_norm (@euclidean_inner_productP R nu)) y) m):
  @is_current_rectifiable_field R h2 n m U K xi->
  @is_locally_metric_lipschitz R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R nu))) U G->
  is_measure_measurable_function
    (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m)
    (@CurrentRectifiablePairingQuotient.value R n nu m
      (current_rectifiable_field_locus xi) G xi
      (@current_test_value R h2 nu (fun _:R_n R nu=>True)
        (fun (y:R_n R nu) (_:True)=>norm_full_domain_interior
          (inner_norm (@euclidean_inner_productP R nu)) y) m phi)).
Proof.
move=>hXi hLocal.
pose X:=R_n R m.
pose Y:=R_n R n.
pose Z:=R_n R nu.
pose W:=current_rectifiable_field_locus xi.
pose hFullX:=fun (a:X) (_:True)=>norm_full_domain_interior
  (inner_norm (@euclidean_inner_productP R m)) a.
pose hFullZ:=fun (y:Z) (_:True)=>norm_full_domain_interior
  (inner_norm (@euclidean_inner_productP R nu)) y.
pose k:=@current_test_value R h2 nu (fun _:Z=>True) hFullZ m phi.
have[F [N [Lip [_ [hKN [_ [hAgree [hPositive [hBound _]]]]]]]]]:=
  @current_lipschitz_global_plateau_exists R n nu U hU K G hLocal.
have hFBound:@is_metric_lipschitz_bound R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) setT F Lip.
  split;first exact:ltW hPositive.
  move=>x y _ _;change (inner_norm (@euclidean_inner_productP R nu) (F x-F y)<=
    Lip*inner_norm (@euclidean_inner_productP R n) (x-y));exact:(@hBound x y).
have hF:=metric_lipschitz_of_bound hFBound.
have hOnU:@is_metric_lipschitz R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) U F.
  exists Lip;split;first exact:hPositive.
  exact:(@metric_lipschitz_bound_restrict R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) setT U F Lip
    (fun _ _=>Logic.I) hFBound).
have hFLocal:=metric_lipschitz_is_local hOnU.
have hWAgree:forall x,W x->F x=G x.
  move=>x hWX;apply:hAgree;apply:hKN.
  exact:(@current_rectifiable_locus_in_compact R h2 n m U K xi hXi x hWX).
have hQSame:=@current_rectifiable_pairing_quotient_maps_equal
  R n nu m W F G xi k hWAgree.
rewrite -hQSame.
have hTwo:1<(2:R) by rewrite ltr1n.
have[C [psi hCover]]:=@federer_3_2_18 R m n (2:R) W
  (current_rectifiable_field_rectifiable hXi)
  (@current_rectifiable_locus_measurable R h2 n m U K xi hXi) hTwo.
have[b hIntegral]:=current_rectifiable_field_summable hXi.
pose zeta i:=@RectifiableChartDensity.value R h2 m n (2:R) U K xi
  (C i) (psi i) b hTwo hXi (hCover.1 i).1 (hCover.1 i).2 hIntegral.
have hZeta i:=@RectifiableChartDensity.laws R h2 m n (2:R) U K xi
  (C i) (psi i) b hTwo hXi (hCover.1 i).1 (hCover.1 i).2 hIntegral.
pose composite i:=fun a=>F (psi i a).
have hComposite i:@is_metric_lipschitz R
    (inner_metric_space (@euclidean_inner_productP R m))
    (inner_metric_space (@euclidean_inner_productP R nu)) setT (composite i).
  exact:metric_lipschitz_whole_composite
    (metric_lipschitz_of_bound (rectifiable_chart_global_bound (hCover.1 i).1)) hF.
pose raw i:=@compact_summable_multivector_ambient_value R h2 m m
  (fun _:X=>True) hFullX (zeta i).
pose p i:=@CurrentAreaPairingQuotientTest.value R m nu (composite i) (raw i) k.
have hP i:is_measure_measurable_function (@euclidean_lebesgue_measure R m) (p i).
  have[c hSummable]:=@current_area_pairing_quotient_test_summable R h2 m nu
    (composite i) (hComposite i) (zeta i) phi.
  exact:hSummable.1.
apply:(@rectifiable_chart_measurable_descent R m n (2:R) W C psi
  (extended_real_line R) 0%E
  (@CurrentRectifiablePairingQuotient.value R n nu m W F xi k) p hCover
  (@current_rectifiable_locus_measurable R h2 n m U K xi hXi)
  (@current_rectifiable_pairing_quotient_conull_domain R h2 n nu m
    U hU K xi F k hXi hFLocal)
  (fun y hy=>@current_rectifiable_pairing_quotient_outside R n nu m W F xi k y hy) hP).
move=>i;exact:(@current_rectifiable_pairing_quotient_parameters_almost
  R h2 m n nu (2:R) U hU K xi (C i) (psi i) F k b (zeta i)
  hTwo hXi (hCover.1 i).1 (hCover.1 i).2 hF (hZeta i)).
Qed.
