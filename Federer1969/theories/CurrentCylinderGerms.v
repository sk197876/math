(** Federer (1969), 4.3.15, p. 455. Cylindrical invariance
    propagates the actual support along each axial line.
    A locally rectifiable zero-current has finite support
    locally, so its support cannot contain such a line. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals topology finmap.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanAdditiveGroup
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  MetricClosedBalls MetricOpenShrinking CurrentSpaces CurrentWholeSupportClosed
  CurrentSupportExtensionality CurrentSupportLinearUnion CurrentPushforwardSupport
  CurrentDirac DiracCurrentBounds CurrentTranslations
  IntegralCurrentClassesUP NuRepresentativeZeroDecomposition NuRepresentativeZeroPoints
  CurrentOrientedCylinder CurrentCylinderMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentCylinderGerms.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation M := (real_norm_metric_space hN).
Local Notation U := (fun _ : X => True).
Local Notation hU := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X N x).
Local Notation C m := (@current_space R h2 n U hU m).
Local Notation spt m := (@current_support R h2 n U hU m).
Variable u : X.
Local Notation add := (@current_cylinder_addition R n u).
Local Notation f := (@current_cylinder_height R n u).
Local Notation Cyl j := (@is_oriented_current_cylinder R h2 n j u).
Local Notation Loc j := (@is_locally_rectifiable_current R h2 n U hU j).

(** The support inclusion for a proper image in 4.1.7, p. 359,
    applied to the inverse translation of the cylinder in
    Federer 4.3.15, p. 455. *)
Lemma current_cylinder_support_line j (T : C j) (hT : Cyl j T) t x :
  spt j T x -> spt j T (add t x).
Proof.
move=> hx; pose a := (-t)*:u.
have hx' : spt j (@current_translation_pushforward R h2 n j a T) x.
  by rewrite hT.2.
have [y hy he] := @current_pushforward_support_image R h2 n n j
  U U hU hU T (@euclidean_translation R n a) (fun _ _ => Logic.I)
  (@current_translation_smooth R n a) (@current_translation_proper R h2 n j a T)
  x hx'.
have e : add t x = y.
  rewrite -he /add /euclidean_translation /a scaleNr addrA addrN add0r.
  by [].
by rewrite e.
Qed.

(** The finite point coefficients in 4.1.24, pp. 380–381,
    give finite support to the compact rectifiable germs of
    a degree-zero cylinder in 4.3.15, p. 455. *)
Local Lemma cylinder_zero_rectifiable_support (Q : C 0) :
  @is_rectifiable_current R h2 n U hU 0 Q ->
  exists F : {fset X}, spt 0 Q `<=` [set` F].
Proof.
move=> hQ.
have [K [F [z [hFK ->]]]] := @nu_rectifiable_zero_point_coefficients R h2 n U hU Q hQ.
exists F; rewrite /nu_zero_point_sum.
elim/big_rec: _ => [|i P _ hP].
- move=> x hx.
  exact: False_rect _ ((@current_empty_support_iff_zero R h2 n 0 U hU 0).2
    (erefl _) x hx).
move=> x hx.
have [hi|hp] := @current_support_linear_union R h2 n 0 U hU
  (z (val i))%:~R (@dirac_current R h2 n U hU (val i)) P x hx.
- have he := @dirac_current_support_subset R h2 n U hU (val i) Logic.I x hi.
  by rewrite he; exact: valP i.
exact: hP x hp.
Qed.

(** Source for [current_cylinder_locally_rectifiable_zero]:
    the positive-degree conclusion of Federer 4.3.15, p. 455,
    is for nonzero currents. A zero-degree locally rectifiable
    current has a finite point support near each point by
    the localization in 4.1.24, p. 381. *)
Theorem current_cylinder_locally_rectifiable_zero (T : C 0) :
  Loc 0 T -> Cyl 0 T -> T = 0.
Proof.
move=> hRect hT.
apply: (@current_empty_support_iff_zero R h2 n 0 U hU T).1=> x hx.
have [Q [hQ hGerm]] := @hRect x Logic.I.
have [F hF] := cylinder_zero_rectifiable_support hQ.
pose E : set M := [set` F] `\` [set x].
have hEC : compact E.
  apply: finite_compact.
  have hSub : E `<=` [set` F] by move=> y hy; exact hy.1.
  exact: (sub_finite_set hSub (finite_fset F)).
pose W : set M := (~` spt 0 (T-Q)) `&` (~` E).
have hW : open W.
  apply: openI; apply: closed_openC.
  - exact: (@current_whole_support_closed R h2 n 0 hU (T-Q)).
  exact: compact_closed (@metric_hausdorff R M) hEC.
have hxW : W x by split=> //; move=> [_ h]; exact: h erefl.
have [r [hr hRW]] := @metric_open_contains_closed_ball R M W x hW hxW.
have hBall : @metric_closed_ball R M x r (add r x).
  rewrite /metric_closed_ball /= real_norm_metric_distanceE
    (real_seminorm_subtract hN.1 x (add r x)) /add addrK.
  by rewrite (real_seminorm_scale hN.1 r u) hT.1 mulr1 gtr0_norm // lexx.
have hx' : spt 0 T (add r x) := current_cylinder_support_line hT r hx.
have hAt := hRW _ hBall.
have hSupport := @current_support_linear_union R h2 n 0 U hU 1 Q (T-Q).
have e : 1 *: Q+(T-Q) = T by rewrite scale1r addrCA subrr addr0.
rewrite e in hSupport.
have [hQAt|hDiff] := hSupport _ hx'; last exact: hAt.1 hDiff.
apply: hAt.2; split; first exact: hF _ hQAt.
move=> he.
have hf := @current_cylinder_height_addition R n u hT.1 r x.
rewrite he in hf.
have h0 := congr1 (fun t : R => t-f x) hf.
rewrite subrr addrK in h0.
by rewrite -h0 ltxx in hr.
Qed.

(** Source for [federer_4_3_15_positive_degree]: Federer
    4.3.15, p. 455. Every nonzero locally rectifiable cylinder
    has the positive degree needed for the axial slice. *)
Theorem federer_4_3_15_positive_degree j (T : C j) :
  Loc j T -> Cyl j T -> T <> 0 -> (0 < j)%N.
Proof.
case: j T => [|j] T hR hC hNZ; last exact: ltn0Sn.
exact: False_rect _ (hNZ (current_cylinder_locally_rectifiable_zero hR hC)).
Qed.
End CurrentCylinderGerms.
