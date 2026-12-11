(** Giusti (2003), section 10.2, Proposition 10.3, (10.34).
    The zero-trace volume comparison on an interior ball has
    the uniform quadratic Hessian bound. Keep the actual weak
    derivatives and the compact approximants of the comparison. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP
  EuclideanRankOneInner FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP NormOpenDomainLaws EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureUP MeasureRestriction MeasureIntegralUP
  PartialFunctionBasic MeasurableFunctionUP SummableRealFunctionUP
  ExtendedRealOrderLimit SymmetricForms SymmetricOperatorNorm EllipticSystemForms CurrentMapDifferential
  TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryTranslationPatch BoundaryTranslationWeakDerivative
  BoundaryGradientCoordinateLtwo BoundaryTangentialGradientMoment.
From Giusti2003 Require Import InteriorBallHomothety InteriorBallHessianScaling
  InteriorDirichletVolumeSolution InteriorVolumeTranslation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorVolumeHessianComparison.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation B z r := [set x : E | NX (x-z)<r].
Local Notation hB z r := (@giusti_10_35_ball_open_interior R m z r).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation M W T f := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> T))).
Local Notation MY W f a := (M W YT f /\ I W (fun x => (NY (f x))^+2) a).
Local Notation MH W f a := (M W HT f /\ I W (fun x => (NH (f x))^+2) a).
Local Notation D W f := (@current_map_differential R m k W f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation e := (@coordinate_basis R m).
Local Notation L W := (total_scalar_lp (mu W) (2:R)%:E).
Local Notation Wsq W x := (\sum_(i < m) \sum_(l < m) \sum_(j < k) (W i l j x)^+2).
Local Notation wd z r f i q := (@has_weak_derivative R m (B z r) (hB z r) 1%N
  (gt_one_coordinate_multiindex i) f q).
Variables (A : S_m H R^o 2) (M0 c : R).
Hypotheses (hM : 0 <= M0) (hA : (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z) A <= M0%:E)%E)
  (hc : 0 < c) (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w)).
Local Notation a := (elliptic_form_value A).

Theorem giusti_10_34_ball_volume_hessian_comparison :
  exists C, 0 <= C /\ forall (z : E) r, 0 < r ->
    let U := B z r in
    forall (g : X -> Y) g0, MY U g g0 ->
    exists (u : X -> Y) (F : X -> H) (theta : nat -> X -> Y) p b (a_j b_j : nat -> R)
      (W : 'I_m -> 'I_m -> 'I_k -> X -> R) h,
      MY U u p /\ MH U F b /\
      (forall i j, wd z r (fun x => u x j) i (fun x => F x (e i) j)) /\
      (forall phi, is_elliptic_system_test U phi -> exists s : R,
        I U (fun x => a (F x) (D U phi x)) s /\ I U (fun x => dotY (g x) (phi x)) s) /\
      p <= r^+2*b /\ b <= (2*(c^-1)^+2)*r^+2*g0 /\
      (forall j, is_elliptic_system_test U (theta j)) /\
      (forall j, MY U (fun x => theta j x-u x) (a_j j)) /\
      (forall j, MH U (fun x => D U (theta j) x-F x) (b_j j)) /\ Lim a_j /\ Lim b_j /\
      (forall i l j, L U (W i l j) /\ wd z r (fun x => F x (e l) j) i (W i l j)) /\
      I U (fun x => Wsq W x) h /\ 0 <= h <= C*g0.
Proof.
have [C [hC hHess]] := @giusti_10_34_scaled_ball_hessian R n k A M0 c hM hA hc hRank.
exists C; split; first exact hC.
move=> z r hr U g g0 hg.
pose P := B (0:E) r.
pose tau x := (z+x : E).
pose inv x := (-z+x : E).
have eP : [set x : E | U (tau x)] = P.
  apply: funext=> x.
  change ((is_true (NX ((z+x)-z)<r)) = (is_true (NX (x-0)<r))).
  by rewrite [z+x]addrC addrK subr0.
have eU : [set x : E | P (inv x)] = U.
  apply: funext=> x.
  change ((is_true (NX ((-z+x)-0)<r)) = (is_true (NX (x-z)<r))).
  by rewrite subr0 [(-z)+x]addrC.
have hP x (hx : U (tau x)) : norm_domain_interior NX [set y : E | U (tau y)] x.
  move: hx.
  change ([set y : E | U (tau y)] x -> norm_domain_interior NX [set y : E | U (tau y)] x).
  rewrite eP.
  exact: (@giusti_10_35_ball_open_interior R m (0:E) r x).
have [u [F [theta [p [b [a_j [b_j [hu [hF [hG [hW [hP0 [hGrad [ht [ha [hb [hLa hLb]]]]]]]]]]]]]]]]] :=
  @giusti_10_33_ball_volume_solution R n k A c hc hRank z r hr g g0 hg.
have hT (V0 : lmodType R) (v : V0 -> V0 -> R) (hV : is_inner_product v) :=
  @giusti_10_34_translated_field_moment R m z U V0 v hV.
have hU0 := @hT Y _ hY u p hu.1 hu.2.
have hF0 := @hT H _ hH F b hF.1 hF.2.
have hG0 := @hT Y _ hY g g0 hg.1 hg.2.
rewrite eP in hU0 hF0 hG0.
have hW0 := @giusti_10_34_translated_volume_equation R m k z U (hB z r) A F g hW.
rewrite eP in hW0.
have hAp j := @giusti_10_34_translated_dirichlet_test R m k z U hP u F (theta j) (a_j j) (b_j j)
  (ht j) (ha j).1 (ha j).2 (hb j).1 (hb j).2.
rewrite eP in hAp.
have [W [q [hDW [hWq hQ]]]] := @hHess r hr
  (fun x => u (tau x)) (fun x => g (tau x)) (fun x => F (tau x)) (fun j x => theta j (tau x))
  p b g0 a_j b_j hU0 hF0 hG0 hP0 hGrad hW0
  (fun j => (hAp j).1) (fun j => (hAp j).2.1) (fun j => (hAp j).2.2) hLa hLb.
have eImage := @giusti_10_34_translated_domain R m (-z)%R P.
rewrite eU in eImage.
have hCancel : cancel inv tau.
  by move=> x; change (z+(-z+x)=x); rewrite addNKr.
have [hMass [hUM hmE]] := @giusti_10_35_ball_restricted_measure R m z r hr.
have [_ [hPM _]] := @giusti_10_35_ball_restricted_measure R m (0:E) r hr.
pose W0 i l j x := W i l j (inv x).
exists u,F,theta,p,b,a_j,b_j,W0,q; split; first exact hu.
split; first exact hF.
split.
- move=> i j; have h := hG i j.
  have e0 : (@norm_open_ball_domain_interior R X NX (inner_norm_real_norm hX) z r) = hB z r
    := Prop_irrelevance _ _.
  by rewrite e0 in h.
split; first exact hW.
split; first exact hP0.
split; first exact hGrad.
split; first exact ht.
split; first exact ha.
split; first exact hb.
split; first exact hLa.
split; first exact hLb.
split.
- move=> i l j.
  have hi := @giusti_10_26_gradient_coordinate_ltwo R m k E (mu P) (hm P) _ b hF0.1 hF0.2 l j.
  have [hSq _] := @giusti_10_3_scalar_lp_quadratic_moment R E (mu P) (hm P) (W i l j) (hDW i l j).1.
  have [h0 [_ h1]] := @giusti_10_1_translated_weak_derivative R m (-z)%R U P (hB z r) (hB (0:E) r)
    eImage hUM hPM _ (ltW hMass) hmE i _ _ _ hi (hDW i l j).1 hSq (hDW i l j).2.
  split; first exact h0.
  have e0 : (fun x => F (tau (inv x)) (e l) j) = fun x => F x (e l) j.
    by apply: funext=> x; rewrite hCancel.
  by rewrite e0 in h1.
split; last exact hQ.
have h := @giusti_10_1_translation_patch_integral R m (-z)%R U (fun x => Wsq W x) q.
by rewrite eImage in h; exact: h hWq.
Qed.
End InteriorVolumeHessianComparison.
