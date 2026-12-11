(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 4.1.30, p. 388:
    a compact summable simple-tangent Hausdorff density
    defines an actual flat current. Follow the
    original injective-chart reduction: use 3.2.18,
    apply 4.1.25 to arbitrary real Omega
    densities, then take a mass limit in
    one common compact index by 4.1.17.
    Neither integer multiplicities nor normality is assumed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentCoefficientNorms CurrentSpaces CurrentMassSealed
  SmoothCompactSet CurrentRectifiableFieldUP CurrentRectifiableSourceUP
  CurrentRectifiableSourceArithmetic CurrentRectifiableChartCurrents CurrentTotalDensityMassBound
  FlatCurrentsUP FlatCurrentClosure FlatCurrentMassLimits
  CharacteristicFunctionUP CharacteristicFunctionSealed
  RectifiableCompactChartsUP RectifiableCompactChartLaws RectifiableChartFinitePrefixes
  SummableIncreasingCutoffTails TotalScalarCutoff
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  SummableRealFunctionUP HausdorffMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_simple_density_flat]: actual
    flatness of the source H^m wedge xi
    used throughout 4.1.30, pp. 387–388.
    Every chart, source density, flat image,
    common compact index and residual mass bound
    is derived from the original field hypotheses. *)
Theorem current_rectifiable_simple_density_flat (R:realType)
    (h2:(1+1:R)!=0) n m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (T:@current_space R h2 n U hU m):
  @is_current_rectifiable_field R h2 n m U K xi->
  @is_current_rectifiable_source R h2 n m U hU xi T->
  @is_flat_current R h2 n m U hU T.
Proof.
move=>hXi hT.
pose X:=R_n R n.
pose V:=exterior_power X m.
pose VN:=@current_vector_mass R h2 n m.
pose hVN:=@current_vector_mass_real_norm R h2 n m.
pose H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hH:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose W:=current_rectifiable_field_locus xi.
have[C [f [L [P [hCover [hFlat [hAction hSupport]]]]]]]:=
  @current_rectifiable_chart_currents_exists R h2 n m U hU K xi hXi.
pose A:=fun i=>f i @` C i.
have hDisjoint:forall i j,i!=j->forall x,A i x->A j x->False.
  exact:hCover.2.1.
have hMeas i:measure_measurable H (A i).
  apply:(@rectifiable_chart_piece_measurable R m n 2%R W (A i)).
  split;first exact:(hCover.1 i).2.
  exists (C i),(f i);split;first exact:(hCover.1 i).1;reflexivity.
have[b hIntegral]:=current_rectifiable_field_summable hXi.
have hCoverage:measure_almost_everywhere H [set x|VN (xi x)=0 \/
    exists N,rectifiable_chart_prefix A N x].
  have hCovered:measure_almost_everywhere H [set x|W x->(\bigcup_i A i) x].
    exact:(measure_almost_everywhere_on_implication H W _).1 hCover.2.2.
  apply:(measure_almost_everywhere_mono hH _ hCovered)=>x hX.
  case:(eqVneq (xi x) 0)=>[hZero|hNonzero].
  - left; rewrite hZero; exact (@real_seminorm_zero R V VN hVN.1).
  - have[i _ hI]:=hX hNonzero.
    right;exists i.+1,i;split;first exact:ltnSn;exact:hI.
have[a [hTailIntegral hTailSmall]]:=@summable_increasing_cutoff_tails R X H hH
  (fun x=>VN (xi x)) b (fun N=>rectifiable_chart_prefix A N)
  (fun x=>real_seminorm_nonnegative hVN.1 (xi x)) hIntegral
  (rectifiable_chart_prefix_measurable hH hMeas)
  (@rectifiable_chart_prefix_increasing _ A) hCoverage.
pose S N:=\sum_(i:'I_N) P i.
pose density N:=fun x=>\sum_(i:'I_N) @CharacteristicFunction.value R X (A i) x*:xi x.
have hSFlat N:@is_flat_current_supported_in R h2 n m U hU L (S N).
  pose F:=@flat_current_subspace R h2 n m U hU L.
  change (F (\sum_(i:'I_N) P i)).
  apply:big_ind;first exact:subspace_zero.
  - move=>Q R0;exact:subspace_add.
  - move=>i _;exact:hFlat.
have hSAction N:@is_current_rectifiable_source R h2 n m U hU (density N) (S N).
  exact:(@current_rectifiable_source_finite_sum_action R h2 n m U hU
    [the finType of 'I_N] (fun i x=>@CharacteristicFunction.value R X (A i) x*:xi x)
    (fun i=>P i) (fun i=>hAction i)).
have hResidualMass N:(@CurrentMass.value R h2 n m U hU (T-S N)<=(a N)%:E)%E.
  pose residual:=fun x=>xi x-density N x.
  have hResidualAction:=@current_rectifiable_source_difference_action R h2 n m U hU
    xi (density N) T (S N) hT (hSAction N).
  have hNorm:(fun x=>VN (residual x))=
      total_scalar_cutoff (~` rectifiable_chart_prefix A N) (fun x=>VN (xi x)).
    apply:funext=>x.
    exact:(@rectifiable_chart_prefix_residual_norm R X V VN hVN.1 A xi hDisjoint N x).
  have hNormIntegral:is_measure_integral H (real_total_integrand (fun x=>VN (residual x))) (a N)%:E.
    by rewrite hNorm.
  exact:(@current_total_density_mass_bound R h2 n m U hU H hH residual
    (T-S N) (a N)%:E hNormIntegral hResidualAction).
exists L;apply:(@flat_current_mass_approximation_closed R h2 n m U hU L T)=>epsilon hEpsilon.
have[N hN]:=hTailSmall epsilon hEpsilon.
exists (S N);split;first exact:hSFlat.
apply:(le_lt_trans (hResidualMass N)).
rewrite lte_fin;exact:hN N (leqnn N).
Qed.
