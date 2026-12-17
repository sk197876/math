(** Federer (1969), 4.3.14, p. 454. Dilation invariance of the
    infinite radial current follows from the dilation of its caps. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  CurrentSpaces CurrentSupportGeometry CurrentSupportLinearUnion CurrentSupportExtensionality
  CurrentDilation DeformationTheoremDilation
  CurrentOrientedCone CurrentConeDilationAlgebra CurrentConeRadialProduct
  CurrentConeRadialCaps CurrentConeRadialCapScaling.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialFixed.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation U := (@setT X).
Local Notation hU := (fun (x : X) (_ : True) => norm_full_domain_interior N x).
Local Notation C j := (@current_space R h2 n U hU j).
Local Notation spt j := (@current_support R h2 n U hU j).
Local Notation DT j := (@current_test_space R h2 n U hU j).
Local Notation d := (1+k)%N.
Local Notation D a ha T := (@current_dilation R h2 n d a ha T).
Variable Q : C k.
Hypothesis hQ : spt k Q `<=` [set x : X | N x = 1].
Hypothesis hQc : @compact XT (spt k Q).
Local Notation Cap r hr := (@current_cone_radial_cap R h2 n k Q hQ r hr).
Local Notation T := (@current_cone_radial_product R h2 n k Q hQ).

(** Federer (1969), 4.3.14, p. 454. The cap of radius [r]
    has the same germ as the ray current in the open ball, while
    its image under [mu_a] is the cap of radius [ar]. The
    residual supports therefore avoid any fixed point when [ar]
    is larger than its radius. *)
Theorem current_cone_radial_product_fixed : is_oriented_current_cone T.
Proof.
move=> a ha.
have hOut : spt d (D a ha T-T) `<=` set0.
  move=> x hx.
  pose r := (N x+1)/a.
  have hN1 : 1 <= N x+1 by rewrite lerDr inner_norm_nonnegative.
  have hr0 : 0 < N x+1 := lt_le_trans ltr01 hN1.
  have hr : 0<r by rewrite /r divr_gt0.
  pose b := a*r.
  pose hb := mulr_gt0 ha hr.
  have hbE : b = N x+1 by rewrite /b /r mulrC divfK ?(gt_eqF ha).
  have hxb : N x < b by rewrite hbE ltrDl ltr01.
  have hScale : D a ha (Cap r hr) = Cap b hb.
    rewrite (@current_cone_radial_cap_scale R h2 n k Q hQc hQ r hr)
      (@current_cone_radial_cap_scale R h2 n k Q hQc hQ b hb).
    exact: (@current_cone_dilation_multiply R h2 n d a r ha hr (Cap 1 (@ltr01 R))).
  have hTail b' (hb' : 0<b') := @current_cone_radial_cap_tail_support R h2 n k Q hQ b' hb'.
  have hDilation : spt d (D a ha T - Cap b hb) `<=` [set z : X | b <= N z].
    rewrite -hScale -current_cone_dilation_subtract=> z hz.
    have [y hy <-] := @deformation_dilation_support R h2 n a ha d (T-Cap r hr) z hz.
    have hy' := hTail r hr y hy.
    change (b <= N (a *: y)).
    rewrite /b inner_normZ (gtr0_norm ha) ler_pM2l //.
  have hAlg : (-1:R) *: (T-Cap b hb) + (D a ha T-Cap b hb) = D a ha T-T.
    by rewrite scaleN1r opprB [D a ha T-Cap b hb]addrC addrACA subrr add0r addrC.
  have hSupp := @current_support_linear_union R h2 n d U hU (-1:R)
    (T-Cap b hb) (D a ha T-Cap b hb) x ltac:(by rewrite hAlg).
  have h : b <= N x by case: hSupp=> hx'; [exact: (hTail b hb x hx')|exact: (hDilation x hx')].
  by rewrite leNgt hxb in h.
apply/eqP; rewrite -subr_eq0; apply/eqP.
exact: (@current_empty_support_iff_zero R h2 n d U hU _).1 hOut.
Qed.
End CurrentConeRadialFixed.
