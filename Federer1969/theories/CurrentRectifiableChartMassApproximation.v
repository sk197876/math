(** Federer (1969), 4.1.30, p. 388:
    finite prefixes of the original disjoint
    chart currents converge in mass in
    one compact flat index. Retain the
    actual residual estimates from the preceding
    real-density flatness proof for the final
    Lipschitz-image action limit. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading CurrentCoefficientNorms CurrentSpaces
  CurrentMassSealed SmoothCompactSet FlatCurrentsUP FlatCurrentClosure FlatCurrentMassLimits
  CharacteristicFunctionSealed MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP HausdorffMeasure SummableRealFunctionUP TotalScalarCutoff
  RectifiableCompactChartsUP RectifiableCompactChartLaws RectifiableChartFinitePrefixes
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP CurrentRectifiableSourceArithmetic
  CurrentTotalDensityMassBound SummableIncreasingCutoffTails.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_chart_mass_approximation]: the
    original L1 chart reduction in 4.1.30,
    p. 388. The compact index is
    fixed throughout; support of the limit
    and its flat membership follow from
    the earlier mass closure rather than
    appear as additional premises. *)
Theorem current_rectifiable_chart_mass_approximation
    (R:realType) (h2:(1+1:R)!=0) n m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K L:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (C:nat->set (R_n R m)) (psi:nat->R_n R m->R_n R n)
    (P:nat->@current_space R h2 n U hU m)
    (T:@current_space R h2 n U hU m):
  @is_current_rectifiable_field R h2 n m U K xi->
  @is_current_rectifiable_source R h2 n m U hU xi T->
  @is_rectifiable_compact_chart_cover R m n (2:R)
    (current_rectifiable_field_locus xi) C psi->
  (forall i,@is_flat_current_supported_in R h2 n m U hU L (P i))->
  (forall i,@is_current_rectifiable_source R h2 n m U hU
    (fun y=>@CharacteristicFunction.value R (R_n R n) (psi i @` C i) y*:xi y) (P i))->
  @is_flat_current_supported_in R h2 n m U hU L T /\
  (forall N,@is_flat_current_supported_in R h2 n m U hU L (\sum_(i:'I_N) P i)) /\
  forall epsilon:R,0<epsilon->exists N,forall j,(N<=j)%N->
    (@CurrentMass.value R h2 n m U hU (T-\sum_(i:'I_j) P i)<epsilon%:E)%E.
Proof.
move=>hXi hT hCover hFlat hAction.
pose X:=R_n R n.
pose V:=exterior_power X m.
pose VN:=@current_vector_mass R h2 n m.
pose hVN:=@current_vector_mass_real_norm R h2 n m.
pose H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hH:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose W:=current_rectifiable_field_locus xi.
pose A:=fun i=>psi i @` C i.
have hDisjoint:forall i j,i!=j->forall x,A i x->A j x->False:=hCover.2.1.
have hMeas i:measure_measurable H (A i).
  apply:(@rectifiable_chart_piece_measurable R m n (2:R) W (A i)).
  split;first exact:(hCover.1 i).2.
  exists (C i),(psi i);split;first exact:(hCover.1 i).1;reflexivity.
have[b hIntegral]:=current_rectifiable_field_summable hXi.
have hCoverage:measure_almost_everywhere H [set x|VN (xi x)=0 \/
    exists N,rectifiable_chart_prefix A N x].
  have hCovered:measure_almost_everywhere H [set x|W x->(\bigcup_i A i) x].
    exact:(measure_almost_everywhere_on_implication H W _).1 hCover.2.2.
  apply:(measure_almost_everywhere_mono hH _ hCovered)=>x hX.
  case:(eqVneq (xi x) 0)=>[hZero|hNonzero].
  - left;rewrite hZero;exact: (real_seminorm_zero hVN.1).
  - have[i _ hI]:=hX hNonzero.
    right;exists i.+1,i;split; [exact: ltnSn | exact: hI].
have[a [hTailIntegral hTailSmall]]:=@summable_increasing_cutoff_tails R X H hH
  (fun x=>VN (xi x)) b (fun N=>rectifiable_chart_prefix A N)
  (fun x=>real_seminorm_nonnegative hVN.1 (xi x)) hIntegral
  (rectifiable_chart_prefix_measurable hH hMeas)
  (@rectifiable_chart_prefix_increasing _ A) hCoverage.
pose S N:=\sum_(i:'I_N) P i.
pose density N:=fun x=>\sum_(i:'I_N) @CharacteristicFunction.value R X (A i) x*:xi x.
have hSFlat N:@is_flat_current_supported_in R h2 n m U hU L (S N).
  change ((@flat_current_subspace R h2 n m U hU L) (\sum_(i:'I_N) P i)).
  apply:big_ind;first exact: (@subspace_zero R _ (@flat_current_subspace R h2 n m U hU L)).
  - move=>Q R0 hQ hR0;exact: (@subspace_add R _ (@flat_current_subspace R h2 n m U hU L) Q R0 hQ hR0).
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
  have hNormIntegral:is_measure_integral H
      (real_total_integrand (fun x=>VN (residual x))) (a N)%:E.
    by rewrite hNorm.
  exact:(@current_total_density_mass_bound R h2 n m U hU H hH residual
    (T-S N) (a N)%:E hNormIntegral hResidualAction).
have hMass:forall epsilon:R,0<epsilon->exists N,forall j,(N<=j)%N->
    (@CurrentMass.value R h2 n m U hU (T-S j)<epsilon%:E)%E.
  move=>epsilon hEpsilon;have[N hN]:=hTailSmall epsilon hEpsilon.
  exists N=>j hNj.
  apply:(le_lt_trans (hResidualMass j));rewrite lte_fin;exact:hN j hNj.
split;first exact:(@flat_current_mass_sequence_limit R h2 n m U hU L S T hSFlat hMass).
by split.
Qed.
