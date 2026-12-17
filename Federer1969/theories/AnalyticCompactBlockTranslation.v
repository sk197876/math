(** Federer (1969), 4.3.18, p. 458. Translating the chosen
    centre of an analytic compact block carries the defining
    equations, the component and the signed orientation.
    The component and compactness conditions are those of
    4.2.28, pp. 433–434. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  NormRegularity NormClassZeroTopology EuclideanAdditiveGroup ContinuousSectionComponents
  AnalyticChainBlockTranslation AnalyticChainStratumCalculus AnalyticChainCompactBlockUP
  FunctionalAnalyticSubmanifoldUP FunctionalAnalyticManifold
  AnalyticChainBlockOrientation AnalyticChainOrientationField
  AnalyticSubmanifoldUP EuclideanSubmanifoldComponents SubmanifoldOrientationUP SubmanifoldOrientationBasic
  CurrentSpaces CurrentTranslations SubmanifoldOrientationTranslation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticCompactBlockTranslation.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation Full := (@setT X).
Local Notation hFull := (fun x : X => fun _ : True => @norm_full_domain_interior R X N x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Block := (@is_analytic_compact_block R h2 n m Full hFull).
Local Notation shift := (@analytic_block_translate_set R n).
Variable z : X.
Local Notation tr := (@euclidean_translation R n (-z)).
Local Notation back := (@euclidean_translation R n z).

Local Lemma block_translate_set_image (A : set XT) : shift z A=tr @` A.
Proof.
apply/seteqP; split=> x.
- by move=> hx; exists (z+x); [|rewrite /euclidean_translation addrA addNr add0r].
- move=> [a ha <-]; change (A (z+(-z+a))).
  by rewrite addrA addrN add0r.
Qed.

(** Source for [analytic_compact_block_translate_to_origin]:
    the recentering of the compact block in Federer 4.3.18,
    p. 458, preserving both original signed orientations. *)
Theorem analytic_compact_block_translate_to_origin (T : C) :
  (0 < m)%N -> Block T -> Block (@current_translation_pushforward R h2 n m (-z) T).
Proof.
move=> hm [U [S [a [f [g [hP h]]]]]].
move: h=> [ha [hU [hK [hKU [D0 [c [hD [hc hT]]]]]]]].
pose B := @connected_component XT S a.
pose U' := shift z U.
pose S' := shift z S.
pose f' i x := f i (z+x).
pose g' x := g (z+x).
pose a' := tr a.
pose D' x := D0 (z+x).
have hP' := @analytic_chain_stratum_translate_presentation R n m U S f g z hP.
have ha' : S' a' by rewrite /S' block_translate_set_image; exists a.
pose B' := @connected_component XT S' a'.
have hF := @current_translation_smooth R n (-z).
have hG := @current_translation_smooth R n z.
have htC : continuous (tr : XT -> XT).
  exact: (fun x => @norm_class_zero_continuous_at R X X N N hN hN Full tr x
    (norm_class_continuous (hF 0%N)) Logic.I).
have hbC : continuous (back : XT -> XT).
  exact: (fun x => @norm_class_zero_continuous_at R X X N N hN hN Full back x
    (norm_class_continuous (hG 0%N)) Logic.I).
have eB : B'=tr @` B.
  rewrite /B' /S' block_translate_set_image.
  have hCancel x : back (tr x) = x.
    by rewrite /euclidean_translation addrA addrN add0r.
  have h := @continuous_section_component_image XT XT back S tr hbC
    (fun x _ => htC x) (fun x _ => hCancel x) a ha.
  exact: h.1.
have eShift : B'=shift z B by rewrite block_translate_set_image.
have hK' : compact (closure B').
  rewrite eShift -(@analytic_chain_stratum_translate_closure R n B z) block_translate_set_image.
  exact: continuous_compact (continuous_subspaceT htC) hK.
have hKU' : closure B' `<=` U'.
  rewrite eShift -(@analytic_chain_stratum_translate_closure R n B z).
  by move=> x hx; exact: hKU (z+x) hx.
have hD' x : U' x -> forall i, has_norm_differential N (fun t : R^o => `|t|) U' (f' i) x (D' x i).
  move=> hx i; exact: (@analytic_chain_stratum_translate_differential R n U (f i) z x _ (hD _ hx i)).
have hSM := (@functional_analytic_presentation_exists R n m U S).2 (ex_intro _ f (ex_intro _ g hP)).
have hB := @euclidean_submanifold_component R n m 1%N S a
  (analytic_submanifold_class_one (functional_analytic_submanifold_analytic hSM)).
pose eta b := c *: @analytic_block_field R h2 n m hP.1 D0 B b.
have hEta0 := @analytic_block_component_orienting R n m h2 U S a f g hP hP.1 D0 hm hD.
have hEta : @is_submanifold_orienting_field R h2 n m B eta.
  rewrite /eta; case: hc=> ->.
  - have e : (fun b => 1 *: @analytic_block_field R h2 n m hP.1 D0 B b) =
        @analytic_block_field R h2 n m hP.1 D0 B by apply: funext=> b; rewrite scale1r.
    by rewrite e.
  - have e : (fun b => (-1:R) *: @analytic_block_field R h2 n m hP.1 D0 B b) =
        (fun b => - @analytic_block_field R h2 n m hP.1 D0 B b) by apply: funext=> b; rewrite scaleN1r.
    rewrite e; exact: submanifold_orienting_field_opposite hm hEta0.
have [chi [hChi hChiE]] := @submanifold_orientation_translate_to_origin R h2 n m z B eta T hm hB hEta hT.
exists U', S', a', f', g', hP'.
split=> //; split; first exact: subsetT _.
split=> //; split=> //.
exists D', c; split=> //; split=> //.
move: chi hChi hChiE; rewrite -eB=> chi hChi hChiE.
have eC : (fun y => c *: @analytic_block_field R h2 n m hP'.1 D' B' y)=chi.
  apply: funext=> y.
  have hx : B (z+set_val y).
    have hY : B' (set_val y) := set_valP y.
    have eqAt := congr1 (fun A : set XT => A (set_val y)) eShift.
    by rewrite eqAt in hY.
  pose b : set_type B := @exist XT (fun x => x \in B) (z+set_val y) (mem_set hx).
  have eY : tr (set_val b) = set_val y.
    by change (-z+(z+set_val y) = set_val y); rewrite addKr.
  rewrite (hChiE b y eY) /eta /analytic_block_field.
  by rewrite (Prop_irrelevance hP'.1 hP.1).
by rewrite eC.
Qed.
End AnalyticCompactBlockTranslation.
