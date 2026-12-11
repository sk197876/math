(** Federer (1969), 4.1.30, p. 388:
    the actual target test gives an
    integrable bound for the scalar weighted-coarea
    auxiliary. Use the original real density,
    all compact charts of 3.2.18, and
    exact normalized source lengths. Critical scalar
    zero adds no inverse-Jacobian loss. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import NormDifferentialUP
  RealNormUP NormMetric NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingForms CurrentSpaces
  CurrentCoefficientNorms SmoothCompactSet LipschitzUP
  PartialFunctionUP PartialFunctionBasic PartialAbsolutePartsGraph
  PartialExtendedOrderLoci MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic
  MeasureAbsoluteSummability HausdorffMeasure RectifiableCompactChartsUP
  RectifiableCompactCharts RectifiableDifferentialChartUP
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus
  CurrentRectifiableChartTransfersAlmost CurrentLipschitzLebesgueActionTestBound
  CurrentRectifiablePairingQuotientSealed CurrentRectifiablePairingQuotientLaws
  CurrentRectifiablePairingQuotientDomain CurrentRectifiablePairingQuotientBound
  CurrentRectifiablePairingQuotientTestMeasurable.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_pairing_quotient_test_summable]:
    integrability of the scalar auxiliary in
    the original proof of 4.1.30, p. 388.
    The test bound times the original
    density mass is a genuine L1
    majorant. No lower positive Jacobian bound,
    normality or integer multiplicity is required. *)
Theorem current_rectifiable_pairing_quotient_test_summable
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
  is_measure_summable
    (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m)
    (@CurrentRectifiablePairingQuotient.value R n nu m
      (current_rectifiable_field_locus xi) G xi
      (@current_test_value R h2 nu (fun _:R_n R nu=>True)
        (fun (y:R_n R nu) (_:True)=>norm_full_domain_interior
          (inner_norm (@euclidean_inner_productP R nu)) y) m phi)).
Proof.
move=>hXi hLocal.
pose X:=R_n R n.
pose W:=current_rectifiable_field_locus xi.
pose H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hH:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hFull:=fun (y:R_n R nu) (_:True)=>norm_full_domain_interior
  (inner_norm (@euclidean_inner_productP R nu)) y.
pose k:=@current_test_value R h2 nu (fun _:R_n R nu=>True) hFull m phi.
pose q:=@CurrentRectifiablePairingQuotient.value R n nu m W G xi k.
pose M:=@current_vector_mass R h2 n m.
have hMeas:=@current_rectifiable_pairing_quotient_test_measurable R h2 n nu m
  U hU K xi G phi hXi hLocal.
have hDomain:=@current_rectifiable_pairing_quotient_conull_domain R h2 n nu m
  U hU K xi G k hXi hLocal.
have[B [hB hTestBound]]:=@current_lipschitz_lebesgue_action_test_bound R h2 nu m phi.
have hTwo:1<(2:R) by rewrite ltr1n.
have[C [psi hCover]]:=@federer_3_2_18 R m n (2:R) W
  (current_rectifiable_field_rectifiable hXi)
  (@current_rectifiable_locus_measurable R h2 n m U K xi hXi) hTwo.
pose P i:=[set w|@is_rectifiable_differential_chart_point R m n nu W (C i) (psi i) G w].
have hPoint i:measure_almost_everywhere_on H (psi i @` C i) (P i).
  exact:(@current_rectifiable_chart_transfers_almost R h2 m n nu (2:R) U hU K xi
    (C i) (psi i) G hXi hTwo (hCover.1 i).1 (hCover.1 i).2 hLocal).
pose Good:=[set w|exists i,(psi i @` C i) w /\ P i w].
have hGood:measure_almost_everywhere_on H W Good.
  have hBad:H (\bigcup_i ((psi i @` C i) `\` P i))=0.
    apply:(@measure_null_countable_union R X nat H hH setT _ (countableP _)).
    by move=>i _;exact:hPoint i.
  apply:(measure_null_subset hH _ (measure_null_union hH hCover.2.2 hBad)).
  move=>w [hW hNotGood].
  case:(pselect ((\bigcup_i psi i @` C i) w))=>hIn;last by left;split.
  have[i _ hImage]:=hIn.
  right;exists i;first exact Logic.I.
  split;first exact:hImage.
  move=>hPi;apply:hNotGood;exists i;by split.
have hAll:=measure_almost_everywhere_and hH hDomain
  (measure_almost_everywhere_and hH
    ((measure_almost_everywhere_on_implication _ _ _).1 hGood)
    ((measure_almost_everywhere_on_implication _ _ _).1
      (current_rectifiable_field_tangent hXi))).
pose majorant:=real_total_integrand (fun x:X=>B*M (xi x)).
have hBound:measure_almost_everywhere H
    (partial_extended_le_locus (partial_extended_function_absolute_value q) majorant).
  apply:(measure_almost_everywhere_mono hH _ hAll)=>w [hQDomain [hGoodW hTangentW]].
  case:(pselect (W w))=>hW.
  - have[i [hImage hChart]]:=hGoodW hW.
    have[t hQ]:=hQDomain.
    have[r [hFinite hEstimate]]:=@current_rectifiable_pairing_quotient_chart_bound
      R h2 m n nu W (C i) (psi i) G xi k w t hW hChart
      (hTangentW hW).1 (hTangentW hW).2 hQ.
    rewrite hFinite in hQ.
    exists (`|r|)%:E,(B*M (xi w))%:E;split.
    + exists r%:E;split;first exact:hQ.
      by rewrite abse_EFin.
    + split;first by apply/real_total_integrand_graph.
      rewrite lee_fin.
      apply:(le_trans hEstimate).
      rewrite [B*M (xi w)]mulrC.
      apply:ler_wpM2l;last exact:hTestBound (G w).
      exact:real_seminorm_nonnegative (@current_vector_mass_real_norm R h2 n m).1 (xi w).
  - exists 0%E,(B*M (xi w))%:E;split.
    + exists 0%E;split;first exact:(@current_rectifiable_pairing_quotient_outside
        R n nu m W G xi k w hW).
      by rewrite abse0.
    + split;first by apply/real_total_integrand_graph.
      rewrite lee_fin;apply:mulr_ge0;first exact:ltW hB.
      exact:real_seminorm_nonnegative (@current_vector_mass_real_norm R h2 n m).1 (xi w).
have[b hIntegral]:=current_rectifiable_field_summable hXi.
have hMajorant:is_measure_summable H majorant.
  exists (B*b);exact:(@real_total_integral_scale R X H hH
    (fun x=>M (xi x)) b B hIntegral).
exact:(@measure_dominated_summable R X H hH q majorant hMeas hMajorant hBound).1.
Qed.
