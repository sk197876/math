(** Federer (1969), 4.3.18, p. 459. The proper spatial
    projection of an invariant analytic time-zero trace is
    an analytic oriented cone. The composition equation is
    Pr ∘ q = q ∘ alpha on the entire product space. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws NormRegularity
  EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanOneCoordinate SmoothCompactSet ProperMapUP
  CurrentSpaces CurrentSupportGeometry CurrentProperSupport CurrentProperSupportRestriction
  CurrentEuclideanLinearSmooth CurrentPushforwardSealed CurrentPushforwardCongruence CurrentPushforwardMapAgreement
  CurrentPushforwardDataIndependence
  CurrentLipschitzPushforwardSealed CurrentLipschitzPushforwardSmooth SmoothFormPullbackComposition
  CurrentDilation FlatCurrentsUP IntegralCurrentLocalClasses AnalyticChainUP AnalyticChainGroup
  CurrentTangentProperComposition CurrentTangentProperRescaledMaps CurrentOrientedCone
  AnalyticCurrentBlowupMaps AnalyticCurrentBlowupAction AnalyticCurrentBlowupInvariant
  AnalyticChainLinearSectionImage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupTraceProjection.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation d := (1+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation T i := (real_norm_metric_space (hN i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (N i) x).
Local Notation Range i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation C i := (@current_space R h2 i (Full i) (hFull i) m).
Local Notation spt i := (@current_support R h2 i (Full i) (hFull i) m).
Local Notation Ana i := (@is_analytic_chain R h2 i (Full i) (hFull i) m).
Local Notation Proper i j P f := (@is_current_proper_on_support R h2 i j m
  (Full i) (hFull i) (Full j) P f (Range i)).
Local Notation image i j P f hf hp := (@CurrentPushforward.value R h2 i j m
  (Full i) (Full j) (hFull i) (hFull j) P f (Range i) hf hp).
Local Notation p := (@analytic_blowup_time R n).
Local Notation e := (@euclidean_last_injection_map R 1 n).
Local Notation q := (@euclidean_last_block_map R 1 n).
Local Notation a := (@analytic_blowup_action R n).
Local Notation hA r := (@analytic_blowup_action_class R n r).
Local Notation hq := (@current_euclidean_linear_smooth R d n q (Full d) (hFull d)).

Local Lemma blowup_section_inverse x : q (e x) = x.
Proof. exact: (@euclidean_last_block_injectionK R 1 n x). Qed.

Local Lemma blowup_section_time w : p w=0 -> (e @` setT) w.
Proof.
move=> hw; exists (q w); first exact: Logic.I.
have eW := @analytic_blowup_pair_eta R n w.
change (@analytic_blowup_pair R n (p w) (q w) = w) in eW.
rewrite hw in eW.
transitivity (@analytic_blowup_pair R n 0 (q w)); last exact eW.
have e0 : @euclidean_one_embed R 0 = (0 : X 1).
  by apply/ffunP=> i; rewrite /euclidean_one_embed !ffunE.
change (euclidean_block_join ((0 : X 1),q w) = euclidean_block_join (euclidean_one_embed 0,q w)).
by rewrite e0.
Qed.

Variable P : C d.
Hypothesis hP : Ana d P.
Hypothesis hSP : forall w, spt d P w -> p w=0.
Local Lemma blowup_trace_on_section : spt d P `<=` e @` setT.
Proof. by move=> w hw; apply: blowup_section_time; exact: hSP w hw. Qed.

(** Source for [analytic_blowup_trace_projection_proper]:
    the spatial projection q in Federer 4.3.18, p. 459,
    is proper on the time-zero support. *)
Lemma analytic_blowup_trace_projection_proper : Proper d n P q.
Proof.
exact: (@analytic_section_projection_proper R h2 n d e q blowup_section_inverse m P blowup_trace_on_section).
Qed.
Local Notation hp := analytic_blowup_trace_projection_proper.
Local Notation Q := (image d n P q hq hp).

(** Source for [analytic_blowup_trace_projection_analytic]:
    the projected time-zero trace is analytic in
    Federer 4.3.18, p. 459. *)
Lemma analytic_blowup_trace_projection_analytic : Ana n Q.
Proof.
pose hL := @analytic_section_projection_local R n d q.
have [hI _ _] := hP.
pose hPL := locally_integral_flat_current_is_locally_flat hI.
have h := @analytic_chain_linear_section_image R h2 n d e q blowup_section_inverse
  m P hPL hp hP blowup_trace_on_section.
rewrite (@current_lipschitz_pushforward_smooth R h2 d n m (Full d) (Full n) (hFull d) (hFull n)
  q (Range d) hL hq P hPL hp) in h.
exact h.
Qed.

Hypothesis hInv : forall r (hr : 0 < r), @analytic_blowup_action_image R h2 n m r hr P = P.

(** Source for [analytic_blowup_trace_projection_cone]:
    Pr# C = C in Federer 4.3.18, p. 459, by composition
    of the two proper images (4.1.7, p. 359). *)
Lemma analytic_blowup_trace_projection_cone : @is_oriented_current_cone R h2 n m Q.
Proof.
move=> r hr.
pose g := @current_dilation_map R n r.
pose hg := @current_dilation_smooth R n r.
pose F := fun w => g (q w).
pose G := fun w => q (a r w).
have eFG : F = G.
  apply: funext=> w.
  transitivity (r *: q w); first exact: current_dilation_mapE.
  exact: (esym (@analytic_blowup_pair_space R n (r^-1 * p w) (r *: q w))).
have hpGAll : @is_proper_map (T n) (T n) g.
  have eMap : g = (fun x : X n => r*:(x-0)) by apply: funext=> x; rewrite /g current_dilation_mapE subr0.
  rewrite eMap; exact: (@current_tangent_rescale_map_whole_proper R n 0 r hr).
have hPF : Proper d n P F.
  apply: (@current_proper_support_compact_loci R h2 d n (Full d) (hFull d)
    (Full n) F (Range d) m P).2=> K.
  pose V := g @^-1` smooth_compact_carrier K.
  pose J := @Build_smooth_compact_set R (X n) (N n) (hN n) (Full n) V
    (fun _ _ => Logic.I) (hpGAll _ (smooth_compact_is_compact K)).
  have hQ := (@current_proper_support_compact_loci R h2 d n (Full d) (hFull d)
    (Full n) q (Range d) m P).1 hp J.
  change (@compact (T d) [set x : T d | spt d P x /\ V (q x)]) in hQ.
  change (@compact (T d) [set x : T d | spt d P x /\ V (q x)]).
  exact hQ.
have hPG : Proper d n P G by rewrite -eFG.
pose hpA := @analytic_blowup_action_proper R h2 n m r hr P.
pose A := image d d P (a r) (hA r) hpA.
have eA : A = P := @hInv r hr.
have hpQ' : Proper d n A q by rewrite eA; exact hp.
have hpD : Proper n n Q g.
  have eRange := Prop_irrelevance (@current_dilation_image R n r) (Range n).
  rewrite -eRange.
  exact: (@current_dilation_proper R h2 n m r hr Q).
have eDil : @current_dilation R h2 n m r hr Q = image n n Q g hg hpD.
  exact: current_pushforward_data_independent.
pose hF := @current_smooth_composite_class R d n n (Full d) (Full n) q g (Range d) hq hg.
pose hG := @current_smooth_composite_class R d d n (Full d) (Full d) (a r) q (Range d) (hA r) hq.
have el := @current_tangent_proper_compose R h2 d n n m P q g hq hg hF hp hPF hpD.
have er := @current_tangent_proper_compose R h2 d d n m P (a r) q (hA r) hq hG hpA hPG hpQ'.
have eImage : image d n P F hF hPF = image d n P G hG hPG.
  exact: (@current_pushforward_map_agreement R h2 d n m (Full d) (Full n)
    (hFull d) (hFull n) F G (Range d) (Range d) hF hG P hPF hPG
    (fun w _ => congr1 (fun H : X d -> X n => H w) eFG)).
have eEnd := @current_pushforward_current_congruence R h2 d n m (Full d) (Full n)
  (hFull d) (hFull n) q (Range d) hq A P hpQ' hp eA.
change (@current_dilation R h2 n m r hr Q = Q).
rewrite eDil.
exact: (eq_trans el (eq_trans eImage (eq_trans (esym er) eEnd))).
Qed.
End AnalyticBlowupTraceProjection.
