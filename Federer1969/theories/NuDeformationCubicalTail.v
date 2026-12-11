(** Federer (1969), 4.2.26, p. 431. Weighted estimates for
    the error between the full cubical operators and their
    ordinary finite cuts. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentDomain CurrentSpaces
  CurrentSupportGeometry CurrentMassSealed NormalCurrentsUP
  NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  CurrentSlicesUP MeasureUP MeasureBasic MeasureFiniteClosure
  MeasureDensity MeasureSubsetIntegral PartialFunctionUP PartialFunctionBasic
  SummableRealFunctionUP
  CubicalRetraction CubicalRetractionIntegralWeight CubicalRetractionSymmetry
  AdmissibleDeformationUP AdmissibleDeformationSuperlevel
  DeformationTheoremWeight DeformationTheoremAdmissible
  DeformationTheoremCompact
  DeformationTheoremTranslation DeformationTheoremMass
  NuDeformationCutoffIntegral NuDeformationOrdinaryTailMass
  NuDeformationOrdinaryTailWeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationCubicalTail.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Hypothesis hn : (0 < n)%N.
Variable p i : nat.
Hypothesis hp : (p <= n)%N.
Hypothesis hpi : (p <= i)%N.
Hypothesis hi : (i <= n)%N.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variable a : E.
Hypothesis ha : @cubical_unit_cube R n a.
Local Notation C q := (@current_space R h2 n Full hFull q).
Local Notation massBase q := (@CurrentMass.value R h2 n q Full hFull).
Local Notation spt q := (@current_support R h2 n Full hFull q).
Local Notation v := (@deformation_weight R n p a).
Local Notation hu := (@deformation_weight_admissible R n p a).
Local Notation uc := (@admissible_weight_continuous R n v hu).
Local Notation w x := (@cubical_retraction_weight R n p (x + a)).
Local Notation g j := (@deformation_map R n j a).
Local Notation push := (@deformation_push R h2 n p i a p).
Local Notation step := (@deformation_step R h2 n p i a p).
Variable T : C p.
Hypothesis hT : @is_admissible_current R h2 n v p T.
Local Notation hDeg := (admissible_current_degree hT).
Local Notation hR := hDeg.1.1.1.
Local Notation rho := (@deformation_variation R h2 n p T hR).
Local Notation UT := (current_domain R n Full).
Local Notation mu := (@NormalisedCurrent.measure R h2 n p Full hFull T hR).
Local Notation wf := (partial_function_total
  (fun x : E => @cubical_weight_power R n p (a + x))).
Local Notation valE := (set_val : UT -> E).
Local Notation B r := ([set x : E | 0 < v x /\ ~ (r < v x)]).
Local Notation Cut r := (@nu_deformation_superlevel_cut R h2 n v hu p T hR r).
Local Notation weight z := (admissible_weight_power v p (valE z)).

(** Source for [nu_deformation_cubical_positive_tail]:
    the two weighted annular bounds of 4.2.2, p. 397,
    with the normalisation and displacement constants of
    4.2.9, p. 407. The estimate passes to the limit at a
    finite cut in 4.2.26, p. 431. *)
Lemma nu_deformation_cubical_positive_tail r :
  0 < r -> @is_normal_current R h2 n Full hFull p (Cut r) ->
  (massBase p (push T - push (Cut r)) <=
    (n%:R ^+ p)%:E * measure_subset_upper_integral rho (B r) wf)%E /\
  (massBase p.+1 (step T - step (Cut r)) <=
    (n%:R ^+ p.+1)%:E * measure_subset_upper_integral rho (B r) wf)%E.
Proof.
move=> hr hN.
have hf := @deformation_map_admissible R n p i a hn hp hpi (leqW hi).
have hg := @deformation_map_admissible R n p i.+1 a hn hp (leqW hpi) hi.
have hnR : 0 < (n%:R : R) by rewrite ltr0n.
have hInv : 0 < (n%:R : R)^-1 by rewrite invr_gt0.
have hMu := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n p Full hFull T hR)).
have hPos x : 0 < v x -> 0 < w x.
  by rewrite /deformation_weight (pmulr_lgt0 _ hInv).
have hCut x : spt p (Cut r) x -> 0 < w x.
  move=> hx; apply: hPos; apply: lt_le_trans hr _.
  exact: (@admissible_superlevel_support R h2 n p v hu T hDeg.1 r x hx).
have hMeas q := @current_slice_strict_superlevel_measurable R h2 n Full hFull
  v uc p T hR q.
have hBMeas : measure_measurable mu (valE @^-1` B r).
  exact: (measure_measurable_intersection hMu (hMeas 0)
    (measure_measurable_complement (hMeas r))).
have ePow z : B r (valE z) ->
    ((weight z)%:E = ((n%:R : R)^+p)%:E * @cubical_weight_power R n p (a +
  valE z))%E.
  move=> [hz _]; have hU := hPos _ hz.
  rewrite deformation_weight_power /cubical_weight_power [a + _]addrC
    (gt_eqF hU) -EFinM.
  by rewrite /admissible_weight_power exprVn.
have hPush := @nu_deformation_admissible_push_tail_mass R h2 n
  v hu (g i) hf p T hT r hr.
have hStep := @nu_deformation_admissible_step_tail_mass R h2 n
  v hu (g i) (g i.+1) hf hg p T hT r hr.
split.
- rewrite (@deformation_push_eq R h2 n p i a p T hf hT)
    (@deformation_push_compact R h2 n p i a p (Cut r) hf hn hN hCut).
  apply: le_trans hPush _.
  apply: (@nu_deformation_ordinary_cut_weight_bound R h2 n p T hR
    a (B r) (fun z => weight z) ((n%:R : R)^+p) hBMeas).
    by rewrite exprn_gt0.
  by move=> z hz; rewrite ePow.
rewrite (@deformation_step_eq R h2 n p i a p T hf hg hT)
  (@deformation_step_compact R h2 n p i a p (Cut r) hf hg hn hN hCut).
apply: le_trans hStep _.
apply: (@nu_deformation_ordinary_cut_weight_bound R h2 n p T hR
  a (B r) (fun z => (NX (g i.+1 (valE z) - g i (valE z)) * weight z)%R)
    ((n%:R : R)^+p.+1) hBMeas).
  by rewrite exprn_gt0.
move=> z hz.
have hU := hPos _ hz.1.
have hUi : 0 < @cubical_retraction_weight R n i (valE z + a).
  exact: lt_le_trans hU (cubical_retraction_weight_le _ hpi).
have hD := @deformation_map_step_displacement R n i a (valE z) hi hUi ha.
have hB := le_trans hD (@deformation_sqrt_le R n hn).
rewrite EFinM ePow // exprS EFinM -muleA.
apply: lee_wpmul2r.
  apply: mule_ge0; last exact: cubical_weight_power_ge0.
  by rewrite lee_fin exprn_ge0 ?ltW.
by rewrite lee_fin.
Qed.
End NuDeformationCubicalTail.
