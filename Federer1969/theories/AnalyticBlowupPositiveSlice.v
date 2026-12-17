(** Federer (1969), 4.3.18, p. 459. On almost every
    positive time, the spatial projection of the compact cut's
    slice is the corresponding cut of the dilated spatial block.
    This combines the oriented coefficient with the actual
    rectifiable slicing theorem, 4.3.8(2), pp. 444–445. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  NormRegularity FiniteIndependence EuclideanLinearMaps EuclideanBlockLinearMaps EuclideanOneCoordinate
  EuclideanScalarCoordinateMaps
  CurrentSpaces CurrentDomain CurrentDilation CurrentSupportGeometry CurrentBoundary
  CurrentProperSupport CurrentPushforwardSealed CurrentEuclideanLinearSmooth
  CurrentCoefficientNorms CurrentIntegrationCriterion CurrentMeasurableRestriction CurrentSlicesUP NormalisedCurrentSealed
  NormalCurrentsUP IntegralCurrentClassesUP FlatCurrentsUP CurrentDegreeTransport
  SmoothCompactSet MeasureUP MeasureAlmostUP MeasureAlmostBasic HausdorffMeasure
  LebesgueScalarMeasure LipschitzUP LipschitzBasic
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP CurrentRectifiableDegreeTransport
  CurrentRectifiableSimpleDensityFlat ExteriorGrading ExteriorHomogeneousProducts ExteriorMaps EuclideanSubmanifoldUP
  MapSliceDefinition
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP SubmanifoldOrientationOpenRestriction
  AnalyticChainOrientationField AnalyticChainOrientationAlgebra
  AnalyticCurrentBlowupMaps AnalyticCurrentBlowupDifferential AnalyticCurrentBlowupPresentation
  AnalyticBlowupTimeRegularity AnalyticBlowupTimeOrientationField AnalyticBlowupTimeSliceDensity
  AnalyticBlowupTimeFibreSlice AnalyticBlowupTimePlusSlice AnalyticBlowupProjectedFibre
  AnalyticBlowupSpatialCut SubmanifoldOrientationCompactCut.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupPositiveSlice.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Hypotheses (hm : (0<m)%N) (hmn : (m<=n)%N) (hmd : (m.+1<=1+n)%N).
Local Notation d := (1+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hN i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i j := (@current_space R h2 i (Full i) (hFull i) j).
Local Notation Spt i j := (@current_support R h2 i (Full i) (hFull i) j).
Local Notation Rep i j := (@is_integration_representable_current R h2 i j (Full i) (hFull i)).
Local Notation Mu i j S hS := (@NormalisedCurrent.measure R h2 i j (Full i) (hFull i) S hS).
Local Notation bd := (@current_boundary R h2 d m (Full d) (hFull d)).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Local Notation p := (@analytic_blowup_time R n).
Local Notation q := (@euclidean_last_block_map R 1 n).
Local Notation P := (@euclidean_first_block_map R 1 n).
Local Notation e := (@euclidean_one_embed R).
Local Notation h := (@analytic_blowup_product R n).
Local Notation Dh := (@analytic_blowup_differential R n).
Local Notation J := (@analytic_blowup_pair R n).
Local Notation hp := (@analytic_blowup_time_continuous R n).
Local Notation hq := (@current_euclidean_linear_smooth R d n q (Full d) (hFull d)).
Local Notation hf := (@metric_lipschitz_is_local R (XT d) (XT 1) (Full d) P
  (ex_intro _ 1 (conj ltr01 (@analytic_blowup_time_projection_lipschitz R n)))).
Local Notation Range := (fun (_ : X d) (_ : True) => (Logic.I : True)).
Local Notation Level t := (@current_slice_level R d (Full d) p t).
Local Notation Dil r hr T := (@current_dilation R h2 n m r hr T).
Variable B : set (XT n).
Variable O : set (XT d).
Hypotheses (hO : open O) (hC : compact (closure O)).
Local Notation A := [set w : XT d | 0<p w /\ B (h w)].
Variable D0 : X n -> 'I_(n-m) -> Hom (X n) R^o.
Local Definition positive_slice_differential (w : X d) (i : 'I_(d-m.+1)) :=
  hom_comp (D0 (h w) (cast_ord (@analytic_blowup_codimension n m) i)) (Dh w).
Local Notation D := positive_slice_differential.
Local Notation eta := (@analytic_block_field R h2 n m hmn D0 B).
Local Notation psi := (@analytic_blowup_spatial_coefficient R h2 n m hmn B O D0).
Variables (T : C n m) (S : C d m.+1).
Hypotheses
  (hBM : @is_euclidean_submanifold R n m 1%N B)
  (hAM : @is_euclidean_submanifold R d m.+1 1%N A)
  (hBF : forall K : set (XT n), compact K -> K `<=` Full n ->
    (@hausdorff_measure R (XT n) m (B `&` K) < +oo)%E)
  (hAF : forall K : set (XT d), compact K -> K `<=` Full d ->
    (@hausdorff_measure R (XT d) m.+1 (A `&` K) < +oo)%E)
  (hD0 : forall x, B x -> finite_independent (D0 x))
  (hD : forall w, A w -> finite_independent (D w))
  (hEta : @is_submanifold_orienting_field R h2 n m B eta)
  (hT : @is_submanifold_orientation_current R h2 n m (Full n) (hFull n) B eta T).
Variable xiA : set_type (A : set (XT d)) ->
  real_norm_metric_space (@current_vector_mass_real_norm R h2 d m.+1).
Hypotheses
  (hXiA : @is_submanifold_orienting_field R h2 d m.+1 A xiA)
  (hS : @is_submanifold_orientation_current R h2 d m.+1 (Full d) (hFull d) A xiA S)
  (hXiAt : forall w, xiA w =
    (-1:R)^+(n-m)%N *: @analytic_block_zeta R h2 d m.+1 hmd (D (set_val w))).
Variable hRep : Rep d m.+1 S.
Local Notation OD := (@set_val (X d) (Full d) @^-1` O).
Hypothesis hOD : measure_measurable (Mu d m.+1 S hRep) OD.
Local Notation Q := (@current_measurable_restriction R h2 d m.+1 (Full d) (hFull d) S hRep OD hOD).
Hypothesis hQN : @is_normal_current R h2 d (Full d) (hFull d) m.+1 Q.
Variables (hQ : Rep d m.+1 Q) (hQB : Rep d m (bd Q)).
Local Notation Plus t := (@current_slice_plus R h2 d m (Full d) (hFull d) p hp Q hQ hQB t).
Local Notation Proper Z := (@is_current_proper_on_support R h2 d n m
  (Full d) (hFull d) (Full n) Z q Range).
Local Notation Img Z hz := (@CurrentPushforward.value R h2 d n m
  (Full d) (Full n) (hFull d) (hFull n) Z q Range hq hz).

(** Source for [analytic_blowup_positive_slice]: the positive
    time-slice comparison used in the slab estimate in
    Federer 4.3.18, p. 459. *)
Theorem analytic_blowup_positive_slice :
  measure_almost_everywhere L [set t | forall (ht : 0<t) (ht' : 0<t^-1),
    Mu d m.+1 Q hQ (Level t)=0%E -> Mu d m (bd Q) hQB (Level t)=0%E ->
    exists hpZ : Proper (Plus t),
      Spt n m (Dil t^-1 ht' T-Img (Plus t) hpZ) `<=` ~` (J t @^-1` O)].
Proof.
pose K := @Build_smooth_compact_set R (X d) (N d) (hN d) (Full d)
  (closure O) (subsetT _) hC.
have hK : O `<=` smooth_compact_carrier K := @subset_closure (XT d) O.
have [xi0 [hXi0 [hSrc [hOn hOff]]]] := @submanifold_orientation_compact_cut_density
  R h2 d m.+1 A O hAM hO hAF xiA hXiA S hS hRep hOD K hK.
have hOn0 w : (A `&` O) w -> xi0 w =
    (-1:R)^+(n-m)%N *: @analytic_block_zeta R h2 d m.+1 hmd (D w).
  move=> hw.
  pose x : set_type (A `&` O) := @exist (XT d) (fun v => v \in (A `&` O)) w (mem_set hw).
  pose y : set_type A := @exist (XT d) (fun v => v \in A) w (mem_set hw.1).
  have eX : @submanifold_orientation_restriction R h2 d m.+1 A O xiA x=xiA y.
    rewrite /submanifold_orientation_restriction; congr (xiA _); by apply: val_inj.
  change (xi0 (set_val x) = (-1:R)^+(n-m)%N *: @analytic_block_zeta R h2 d m.+1 hmd (D w)).
  by rewrite hOn eX hXiAt.
pose tr := esym (addn1 m).
pose xi w := exterior_reindex tr (xi0 w).
pose Z := @current_degree_transport R h2 d (Full d) (hFull d) m.+1 (m+1)%N tr Q.
have hXi := @current_rectifiable_field_degree_transport R h2 d (Full d) m.+1 (m+1)%N tr K xi0 hXi0.
have hZ := @current_rectifiable_source_degree_transport R h2 d (Full d) (hFull d)
  m.+1 (m+1)%N tr xi0 Q hSrc.
have hC0 := @analytic_blowup_cut_field_contraction R h2 n m hmn hmd B O D0 hD0 hD xi0 hOn0 hOff.
have hZ0 := @analytic_blowup_cut_field_coefficient_off R h2 n m hmn hmd B O D0 hD xi0 hOn0 hOff.
have he2 : h2 = euclidean_two_nonzero R := Prop_irrelevance _ _.
rewrite {1 2}he2 in hC0.
have hCoef := @analytic_blowup_time_slice_density R h2 n m K xi hXi hf psi hC0 hZ0.
have hAE := @analytic_blowup_time_fibre_slice R h2 n m K xi hXi Z hZ psi hCoef.
apply: (measure_almost_everywhere_mono hL _ hAE)=> t hFib ht ht' hMt hMb.
have [Kx [Xcut [hField [hAction hGerm]]]] :=
  @analytic_blowup_spatial_cut R h2 n m hmn B O D0 T hm hBM hBF hEta hT hO hC t ht ht'.
pose hFlat := @current_rectifiable_simple_density_flat R h2 d (m+1) (Full d) (hFull d) K xi Z hXi hZ.
have ePlus := @analytic_blowup_time_plus_slice R h2 n m Q hQN hQ hQB hFlat t hMt hMb.
pose Lift (w : X d) := if pselect (p w=t)
  then exterior_power_map (hom_as_linear (@euclidean_last_injection_map R 1 n)) m (psi (J t (q w)))
  else 0.
change (@is_current_rectifiable_source R h2 d m (Full d) (hFull d) Lift
  (@map_slice R h2 d 1 m (Full d) (hFull d) P hf Z hFlat (e t))) in hFib.
rewrite ePlus in hFib.
have [hProj eQ] := @analytic_blowup_projected_fibre R h2 n m t Kx
  (fun x => psi (J t x)) Xcut (Plus t) hField hAction hFib.
by exists hProj; rewrite eQ.
Qed.
End AnalyticBlowupPositiveSlice.
