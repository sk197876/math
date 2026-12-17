(** Federer (1969), 4.3.14, p. 454. A locally rectifiable
    dilation-invariant zero-current is supported at the origin. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology num_normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  CurrentSpaces CurrentDirac DiracCurrentBounds CurrentSupportLinearUnion CurrentGermLocalGroup
  LocallyRectifiableZeroPoint IntegralCurrentClassesUP CurrentDilation
  CurrentPushforwardSupport CurrentOrientedCone.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeZeroSupport.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation U := (@setT X).
Local Notation hU := (fun (x : X) (_ : True) => norm_full_domain_interior N x).
Local Notation C := (@current_space R h2 n U hU 0%N).
Local Notation spt := (@current_support R h2 n U hU 0%N).
Local Notation Dil a ha T := (@current_dilation R h2 n 0%N a ha T).

(** Federer (1969), 4.1.24, pp. 381–382, and 4.2.29, p. 435,
    give the integer point mass as the degree-zero rectifiable
    germ. The support at a nonzero point would then be isolated.
    The invariance in 4.3.14, p. 452, preserves the whole radial
    orbit by the support-image law of 4.1.7, p. 359. *)
Lemma current_cone_rectifiable_zero_support (T : C) :
  @is_locally_rectifiable_current R h2 n U hU 0%N T ->
  is_oriented_current_cone T ->
  spt T `<=` [set (0 : X)].
Proof.
move=> hTR hC x hx.
apply: contrapT=> hx0.
have [O [k [hO [hxO [_ hNear]]]]] := @locally_rectifiable_zero_near_dirac R h2 n U hU T
  x U hTR (@openT XT) Logic.I (fun _ _=>Logic.I).
pose a := (k%:~R : R).
pose D := @dirac_current R h2 n U hU x.
have hIsolated y : O y -> spt T y -> y=x.
  move=> hy hty.
  have hSum : (T - a *: D) + a *: D = T by rewrite subrK.
  have h := @current_support_linear_union R h2 n 0%N U hU a D (T-a*:D) y.
  have hIn : spt (a *: D + (T-a*:D)) y by rewrite addrC hSum.
  case: (h hIn)=> ha; last by have := hNear y ha; move=> [_ hAvoid]; exact: False_rect _ (hAvoid hy).
  exact: (@dirac_current_support_subset R h2 n U hU x Logic.I y ha).
have hBall : nbhs (x : XT) O by move: hO; rewrite openE=> h; exact: h x hxO.
have [delta hd hDO] := (metricType_numDomainType.nbhs_mdistP (x : XT) O).1 hBall.
have hxN : 0 < N x by rewrite inner_norm_gt0; apply/eqP.
pose s := 1 + (delta / 2) / N x.
have hEta : 0 < (delta/2)/N x by rewrite divr_gt0 // divr_gt0 // ltr0n.
have hs : 0<s by rewrite /s addr_gt0.
have hS1 : 1<s by rewrite /s ltrDl.
pose y := s *: x.
have hyO : O y.
  apply: hDO.
  change (mdist (x : XT) (y : XT) < delta).
  have eD : x-y = (1-s) *: x by rewrite /y scalerBl scale1r.
  rewrite real_norm_metric_distanceE eD inner_normZ.
  have he : 1-s = - ((delta/2)/N x) by rewrite /s opprD addrA subrr add0r.
  rewrite he normrN (gtr0_norm hEta) divfK ?(gt_eqF hxN) //.
  by rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
have hy : spt T y.
  have hi : 0<s^-1 by rewrite invr_gt0.
  pose hProper := @current_dilation_proper R h2 n 0%N s^-1 hi T.
  have h := @current_pushforward_support_image R h2 n n 0%N U U hU hU T
    (@current_dilation_map R n s^-1) (@current_dilation_image R n s^-1)
    (@current_dilation_smooth R n s^-1) hProper.
  have hIn : spt (Dil s^-1 hi T) x by rewrite (hC _ hi).
  have [z hz he] := h x hIn.
  have eZ : z=y.
    by rewrite /y -he current_dilation_mapE scalerA mulfV ?(gt_eqF hs) // scale1r.
  by rewrite -eZ.
have hxy := hIsolated y hyO hy.
have hNorm := congr1 N hxy.
rewrite /y inner_normZ (gtr0_norm hs) in hNorm.
have hStrict : N x < s * N x by rewrite -{1}(mul1r (N x)) ltr_pM2r //.
by rewrite hNorm ltxx in hStrict.
Qed.
End CurrentConeZeroSupport.
