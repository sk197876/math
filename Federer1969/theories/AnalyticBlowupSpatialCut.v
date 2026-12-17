(** Federer (1969), 4.3.18, p. 459. The spatial density
    of a positive time fibre is the density of the dilation
    of the original oriented block, cut on the lifted open ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  NormRegularity NormClassZeroTopology EuclideanOneCoordinate IsotropyGroupTopology
  CurrentSpaces CurrentDomain CurrentDilation CurrentSupportGeometry CurrentCartesianPointInclusion
  CurrentCoefficientNorms CurrentIntegrationCriterion CurrentMeasurableRestriction CurrentSlicesUP NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  SmoothCompactSet MeasureUP MeasureBasic RadonMeasureUP RadonBorelRegularity HausdorffMeasure
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP EuclideanSubmanifoldUP NormDiffeomorphismSubmanifoldImage
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationCurrentRepresentation SubmanifoldOpenRestriction
  SubmanifoldOrientationOpenRestriction SubmanifoldDiffeomorphismHausdorffFinite
  AnalyticChainOrientationField AnalyticChainCutLocalSupport
  AnalyticCurrentBlowupMaps AnalyticBlowupTimeOrientationField
  AnalyticBlowupTimeFibreCurrent SubmanifoldOrientationDilation SubmanifoldOrientationCompactCut.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupSpatialCut.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Hypothesis hmn : (m<=n)%N.
Local Notation d := (1+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hN i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (N i) x).
Local Notation C := (@current_space R h2 n (Full n) (hFull n) m).
Local Notation UT := (current_domain R n (Full n)).
Local Notation H := (@hausdorff_measure R (XT n) m).
Local Notation Spt := (@current_support R h2 n (Full n) (hFull n) m).
Local Notation Rep := (@is_integration_representable_current R h2 n m (Full n) (hFull n)).
Local Notation h := (@analytic_blowup_product R n).
Local Notation p := (@analytic_blowup_time R n).
Local Notation q := (@analytic_blowup_space R n).
Local Notation J := (@analytic_blowup_pair R n).
Local Notation e := (@euclidean_one_embed R).
Variable B : set (XT n).
Variable O : set (XT d).
Variable D0 : X n -> 'I_(n-m) -> Hom (X n) R^o.
Local Notation eta := (@analytic_block_field R h2 n m hmn D0 B).
Local Notation psi := (@analytic_blowup_spatial_coefficient R h2 n m hmn B O D0).
Variable T : C.
Hypotheses (hM : (0<m)%N) (hB : @is_euclidean_submanifold R n m 1%N B)
  (hFinite : forall K : set (XT n), compact K -> K `<=` Full n -> (H (B `&` K) < +oo)%E)
  (hEta : @is_submanifold_orienting_field R h2 n m B eta)
  (hT : @is_submanifold_orientation_current R h2 n m (Full n) (hFull n) B eta T)
  (hO : open O) (hC : compact (closure O)).
Variable t : R.
Hypotheses (ht : 0 < t) (hr : 0 < t^-1).
Local Notation r := (t^-1).
Local Notation f := (@current_dilation_map R n r).
Local Notation Kt := (J t @^-1` closure O).
Local Notation Ot := (J t @^-1` O).
Local Notation D := (@current_dilation R h2 n m r hr T).
Local Notation Bd := (f @` B).
Local Notation g := (fun x => psi (J t x)).
Local Notation Src := (@is_current_rectifiable_source R h2 n m (Full n) (hFull n)).

(** Source for [analytic_blowup_spatial_cut]: the exact spatial
    germ and the actual cut density in Federer 4.3.18, p. 459. *)
Theorem analytic_blowup_spatial_cut :
  exists (K : smooth_compact_set (hN n) (Full n)) (Q : C),
    @is_current_rectifiable_field R h2 n m (Full n) K g /\ Src g Q /\
    Spt (D-Q) `<=` ~` Ot.
Proof.
have hD := @orientation_dilation_diffeomorphism R n r hr.
have hM' := @norm_diffeomorphism_submanifold_image R n m (Full n) (Full n) B
  f (@current_dilation_map R n r^-1) hD (subsetT B) hB.
have hF := @submanifold_diffeomorphism_local_hausdorff_finite R n m (Full n) (Full n) B
  f (@current_dilation_map R n r^-1) hD (subsetT B) hFinite.
have [chi [hChi [hAct hValue]]] := @submanifold_orientation_dilation R h2 n m B r hr eta T hM hB hEta hT.
have hRep := @submanifold_orientation_integration_representable R h2 n m (Full n)
  (hFull n) Bd chi (subsetT Bd) hM' hF hChi D hAct.
have hJC : continuous (J t : XT n -> XT d).
  have hJ := @current_cartesian_point_inclusion_smooth R 1 n (Full n) (hFull n) (e t).
  exact: (fun x => @norm_class_zero_continuous_at R (X n) (X d) (N n) (N d)
    (hN n) (hN d) (Full n) (J t) x (norm_class_continuous (hJ 0%N)) Logic.I).
have hOt := ((@continuousP (XT n) (XT d) (J t)).1 hJC O hO).
have hKt := @analytic_blowup_time_fibre_inclusion_proper R n t (closure O) hC.
pose K := @Build_smooth_compact_set R (X n) (N n) (hN n) (Full n) Kt (subsetT _) hKt.
have hK : Ot `<=` smooth_compact_carrier K by move=> x hx; exact: (@subset_closure (XT d) O _ hx).
pose A := set_val @^-1` Ot : set UT.
have hLaw := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m (Full n) (hFull n) D hRep).
have hA : measure_measurable (@NormalisedCurrent.measure R h2 n m (Full n) (hFull n) D hRep) A.
  apply: (radon_open_measurable (distribution_representation_radon hLaw)).
  exact: ((@continuousP UT (XT n) set_val).1 (@set_type_val_continuous (XT n) (Full n)) Ot hOt).
pose Q := @current_measurable_restriction R h2 n m (Full n) (hFull n) D hRep A hA.
have [xi [hXi [hSrc [hOn hOff]]]] := @submanifold_orientation_compact_cut_density R h2 n m Bd Ot
  hM' hOt hF chi hChi D hAct hRep hA K hK.
have eH x : h (J t x)=t*:x.
  by rewrite /analytic_blowup_product analytic_blowup_pair_time analytic_blowup_pair_space.
have eF x : f (h (J t x))=x.
  by rewrite current_dilation_mapE eH scalerA mulVf ?scale1r ?gt_eqF.
have eB x : Bd x <-> B (h (J t x)).
  split.
  - move=> [y hy <-]; by rewrite eH current_dilation_mapE scalerA mulfV ?scale1r ?gt_eqF.
  - by move=> hx; exists (h (J t x)); [|rewrite eF].
have eXi : xi=g.
  apply: funext=> x; rewrite /g /psi /analytic_blowup_spatial_coefficient.
  case: pselect=> hX.
  - have hBX : Bd x := (eB x).2 hX.1.2.
    pose b : set_type (B : set (XT n)) :=
      @exist (XT n) (fun y => y \in B) (h (J t x)) (mem_set hX.1.2).
    pose b' : set_type ((Bd `&` Ot) : set (XT n)) :=
      @exist (XT n) (fun y => y \in (Bd `&` Ot)) x (mem_set (conj hBX hX.2)).
    pose c : set_type (Bd : set (XT n)) :=
      @exist (XT n) (fun y => y \in Bd) x (mem_set hBX).
    have hZ : f (set_val b)=set_val c := eF x.
    have ec : @submanifold_orientation_restriction R h2 n m Bd Ot chi b'=chi c.
      rewrite /submanifold_orientation_restriction; congr (chi _); by apply: val_inj.
    change (xi (set_val b')=eta b).
    by rewrite hOn ec (hValue b c hZ).
  - have hMissing : ~ (Bd `&` Ot) x.
      move=> [hb hx]; apply: hX.
      split; last exact hx.
      split; first by rewrite analytic_blowup_pair_time.
      exact: (eB x).1 hb.
    exact: (@hOff x hMissing).
exists K, Q; rewrite -eXi; split=> //; split; first exact hSrc.
have hG := @analytic_chain_cut_interior_agreement R h2 n m (Full n) (hFull n)
  D hRep A hA Ot hOt (fun _ hx => hx).
by move=> x hx; exact: (hG x hx).2.
Qed.
End AnalyticBlowupSpatialCut.
