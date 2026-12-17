(** Federer (1969), 4.3.18, pp. 458–459. The pulled-back
    regular equations give the positive-time analytic block.
    Its oriented Hausdorff integral defines an analytic current
    across the time-zero section. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  CurrentSpaces CurrentCoefficientNorms CurrentSupportGeometry CurrentSupportExtensionality ExteriorGrading
  FunctionalAnalyticManifold AnalyticSubmanifoldUP EuclideanSubmanifoldUP
  EuclideanSubmanifoldComponents SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  AnalyticChainUP AnalyticChainOrientationField AnalyticChainBlockOrientation
  AnalyticChainOrientationAlgebra SubmanifoldOrientationBasic SubmanifoldOrientationActionScale
  CurrentSupportLinearUnion HausdorffMeasure
  AnalyticCurrentBlowupMaps AnalyticCurrentBlowupPresentation AnalyticCurrentBlowupComponent
  AnalyticCurrentBlowupDifferential
  AnalyticBlockLocalOrientationCurrent.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticCurrentBlowupChain.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation d := (1+n)%N.
Local Notation X j := (R_n R j).
Local Notation N j := (inner_norm (@euclidean_inner_productP R j)).
Local Notation hN j := (inner_norm_real_norm (@euclidean_inner_productP R j)).
Local Notation T j := (real_norm_metric_space (hN j)).
Local Notation Full := (@setT (X d)).
Local Notation hFull := (fun x : X d => fun _ : True => @norm_full_domain_interior R (X d) (N d) x).
Local Notation C := (@current_space R h2 d Full hFull m.+1).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 d m.+1)).
Local Notation p := (@analytic_blowup_time R n).
Local Notation h := (@analytic_blowup_product R n).
Local Notation J := (@analytic_blowup_pair R n).
Local Notation Dh := (@analytic_blowup_differential R n).
Variables U S : set (X n).
Variable b : X n.
Variables (f : 'I_(n-m) -> X n -> R) (g : X n -> R).
Hypothesis hP : @is_functional_analytic_presentation R n m U S f g.
Hypothesis hb : S b.
Local Notation B := (@connected_component (T n) S b).
Hypothesis hBU : @closure (T n) B `<=` U.
Local Notation A := [set w : T d | 0 < p w /\ B (h w)].
Local Notation V := (h @^-1` U).
Local Notation S' := [set w : T d | S (h w) /\ p w <> 0].
Local Notation a := (J 1 b).
Local Notation A' := (@connected_component (T d) S' a).
Local Notation F := (fun i w => f (cast_ord (@analytic_blowup_codimension n m) i) (h w)).
Local Notation G := (fun w => g (h w) * p w).
Variable D0 : X n -> 'I_(n-m) -> Hom (X n) R^o.
Hypothesis hD0 : forall x, U x -> forall i,
  has_norm_differential (N n) (fun s : R^o => `|s|) U (f i) x (D0 x i).
Local Notation D w i := (hom_comp (D0 (h w) (cast_ord (@analytic_blowup_codimension n m) i)) (Dh w)).
Local Notation σ := ((-1:R)^+(n-m)%N).

(** Source for [analytic_current_blowup_chain]: the oriented
    current of A, with the local analyticity and support used
    before the boundary trace in Federer 4.3.18, p. 459. *)
Theorem analytic_current_blowup_chain (hm : (m.+1<=d)%N) :
  @is_euclidean_submanifold R d m.+1 1%N A /\ @connected (T d) A /\
  (forall K : set (T d), compact K -> K `<=` Full ->
    (@hausdorff_measure R (T d) m.+1 (A `&` K) < +oo)%E) /\
  exists (eta : set_type (A : set (T d)) -> VT) (P : C),
    @is_submanifold_orienting_field R h2 d m.+1 A eta /\
    @is_submanifold_orientation_current R h2 d m.+1 Full hFull A eta P /\
    @is_analytic_chain R h2 d Full hFull m.+1 P /\
    @current_support R h2 d Full hFull m.+1 P `<=` @closure (T d) A /\
    forall w : set_type (A : set (T d)), eta w =
      σ *: @analytic_block_zeta R h2 d m.+1 hm (fun i => D (set_val w) i).
Proof.
have eA := @analytic_blowup_component R n S b hb.
have hP' := @analytic_blowup_block_presentation R n m U S f g hP.
have ha : S' a.
  split; first by rewrite /h analytic_blowup_pair_time analytic_blowup_pair_space scale1r.
  by rewrite analytic_blowup_pair_time=> /eqP; rewrite oner_eq0.
have hK : @closure (T d) A' `<=` V.
  rewrite -eA; move=> w hw; apply: hBU.
  exact: (@analytic_blowup_component_closure R n S b w hw).
pose E w i := D w i.
have hD := @analytic_blowup_block_differentials R n m U S f g hP D0 hD0.
have hSM := (@functional_analytic_presentation_exists R d m.+1 V S').2
  (ex_intro _ F (ex_intro _ G hP')).
have hM := @euclidean_submanifold_component R d m.+1 1%N S' a
  (analytic_submanifold_class_one (functional_analytic_submanifold_analytic hSM)).
have hC := @component_connected (T d) S' a.
have hField := @analytic_block_component_orienting R d m.+1 h2 V S' a F G
  hP' hP'.1 E (ltn0Sn m) hD.
have [P [hPAct [hPAna [hPS _]]]] := @analytic_block_local_orientation_current
  R h2 d m Full hFull V S' a F G hP' ha (subsetT V) hK E hD.
have hMass := @analytic_block_locally_finite_hausdorff R d m V S' a F G hP' ha hK.
rewrite eA; split; first exact hM.
split; first exact hC.
split; first by move=> K hComp _; exact: hMass K hComp.
pose zeta := @analytic_block_field R h2 d m.+1 hP'.1 E A'.
have eH : hP'.1 = hm := Prop_irrelevance _ _.
pose eta (w : set_type (A' : set (T d))) := σ *: zeta w.
have eSig : σ = 1 \/ σ = -1.
  rewrite -signr_odd; by case: (odd (n-m)); [right; rewrite expr1|left; rewrite expr0].
have hSptSigma : @current_support R h2 d Full hFull m.+1 (σ *: P) `<=`
    @current_support R h2 d Full hFull m.+1 P.
  have h := @current_support_linear_union R h2 d m.+1 Full hFull σ P 0.
  rewrite addr0 in h.
  move=> x hx; case: (h x hx)=> // h0.
  exfalso; exact: ((@current_empty_support_iff_zero R h2 d m.+1 Full hFull 0).2 erefl x h0).
exists eta, (σ *: P).
split.
  rewrite /eta; case: eSig=> e; rewrite e.
  - have eF : (fun w => 1 *: zeta w) = zeta.
      by apply: funext=> w; rewrite scale1r.
    by rewrite eF.
  have eF : (fun w => (-1:R) *: zeta w) = (fun w => -zeta w) by apply: funext=> w; rewrite scaleN1r.
  rewrite eF; exact: submanifold_orienting_field_opposite (ltn0Sn m) hField.
split; first exact: submanifold_orientation_current_action_scale hPAct.
split.
  case: eSig=> ->; first by rewrite scale1r.
  by rewrite scaleN1r; exact: analytic_chain_negate hPAna.
split; first exact: subset_trans hSptSigma hPS.
move=> w.
by rewrite /eta /zeta /analytic_block_field eH.
Qed.
End AnalyticCurrentBlowupChain.
