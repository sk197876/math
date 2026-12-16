(** MK2, Lemma 7.4. Apply Menne's Taylor cutoff outside the
    small-slope ball to the actual nonparametric area integrand.
    The second derivative stays close to the Euclidean form. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals lra.
From Federer Require Import Hom TensorUP GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanHomInnerCharts HomCompositionDeterminant
  InnerNorm HilbertFormCompactness RealNormUP NormClassOneUP NormRegularity NormSmoothFields
  ContinuousMultilinearUP ContinuousMultilinearNorm ContinuousMultilinearSealed
  NormHigherDifferentialUP NormHigherDifferentialUnique.
From Menne2013 Require Import TaylorCutoffTheorem.
From MK2 Require Import AreaIntegrand AreaIntegrandSmooth AreaIntegrandOrigin
  AreaIntegrandTaylorPolynomial.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Modification.
Variable R : realType.
Variables m n : nat.
Local Notation H := (Hom (R_n R m.+1) (R_n R n)).
Local Notation Phi := (@mk2_7_2_area_integrand R m.+1 n).
Local Notation B := (@euclidean_hom_inner_product R m.+1 n).
Local Notation hB := (@euclidean_hom_inner_productP R m.+1 n).
Local Notation N := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation hNS := (scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o N NS hN hNS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o N NS hN hNS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o N NS hN hNS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o N NS hN hNS).
Local Notation DN f j x z := (has_norm_higher_differential N ev ZN setT f j x z).

(** Source for [mk2_7_4_area_integrand_modification]: MK2 7.4,
    with all the derivatives of the cutoff given by their actual
    graph laws. The closeness conclusion refers to the operator norm. *)
Theorem mk2_7_4_area_integrand_modification (epsilon : R) :
  0 < epsilon <= 1 ->
  exists (eta : R) (G : H -> R) (D E : forall j, H -> Z j),
    0 < eta <= 1 /\
    norm_class_all_orders hN hNS setT G /\
    (forall j x, DN Phi j x (D j x) /\ DN G j x (E j x)) /\
    (forall j x, N x <= eta -> D j x=E j x) /\
    (forall x, ZN 2%N (E 2%N x-D 2%N 0) <= epsilon) /\
    (forall x, 2*eta < N x -> G x = 1 + (N x)^+2 / 2) /\
    (forall x v, (1-epsilon) * (N v)^+2 <= ev 2%N [ffun _ : 'I_2 => v] (E 2%N x)) /\
    forall x, ZN 2%N (E 2%N x) <= 1+epsilon.
Proof.
move=> /andP [he hle].
have hClass := @mk2_7_2_area_integrand_smooth R m.+1 n.
have [D hD] := @norm_smooth_fields_exist R H R^o N NS hN hNS setT Phi hClass.
have hActual j x := (hD j).1 x I.
have hCont j := (hD j).2.
have hbasis := @hom_rank_one_baseP R (R_n R m.+1) (R_n R n) m.+1 n
    (@coordinate_basis R m.+1) (@coordinate_basisP R m.+1)
    (@coordinate_basis R n) (@coordinate_basisP R n).
have [Gamma [hGamma hCut]] := @menne_3_21_smooth R H B hB _ _ hbasis 2%N.
pose s := epsilon/Gamma.
have hs : 0 < s by rewrite /s divr_gt0.
have [d [hd hNear]] := (hCont 2%N 0 I).2 s hs.
pose eta := Num.min 1 (d/4).
have hEta : 0 < eta <= 1.
  rewrite /eta lt_min ltr01 divr_gt0 //=.
  by rewrite ge_min lexx.
have hEtaD : eta <= d/4 by rewrite /eta ge_min lexx orbT.
have hDlt : 2*eta < d.
  move: hEtaD; rewrite ler_pdivlMr ?ltr0n //.
  have he0 := (andP hEta).1.
  lra.
have hdelta : 0 < 2*eta by rewrite mulr_gt0 //; exact: (andP hEta).1.
have hOsc x : N (x-0) <= 2*eta -> ZN 2%N (D 2%N x-D 2%N 0) <= s.
  rewrite subr0=> hx.
  have h := hNear x I (le_lt_trans hx hDlt).
  by rewrite add0r in h; exact: ltW h.
have [P [G [E [hP [_ [hGc [hE [hSame [hOut hDiff]]]]]]]]] :=
  hCut Phi 0 (2*eta) s hClass hdelta (ltW hs) D hActual hCont hOsc.
have hClose x : ZN 2%N (E 2%N x-D 2%N 0) <= epsilon.
  have h := hDiff x.
  by rewrite /s mulrC divfK ?lt0r_neq0 in h.
have [_ [_ [A [hA hSlots]]]] := @mk2_7_3_area_origin_differentials R m n.
have hDA := norm_higher_differential_unique hN hNS hZ (hActual 2%N 0) hA.
have hPair v : ev 2%N [ffun _ : 'I_2 => v] (D 2%N 0) = (N v)^+2.
  have h := hSlots v v.
  have heq : [ffun i : 'I_2 => if i == ord0 then v else v] = [ffun _ : 'I_2 => v].
    apply/ffunP=> i; by rewrite !ffunE if_same.
  by rewrite hDA inner_norm_sqr -heq.
have hNz := continuous_multilinear_norm_is_norm hNS (hZ 2%N).
exists eta,G,D,E; split; first exact hEta.
split; first exact hGc.
split; first by move=> j x; split; [exact: hActual|exact: hE].
split.
- move=> j x hx; symmetry; apply: hSame.
  by rewrite subr0 [2*eta]mulrC mulfK ?pnatr_eq0.
split; first exact hClose.
split.
- move=> x hx.
  have hx' : 2*eta <= N (x-0) by rewrite subr0; exact: ltW hx.
  exact: (etrans (hOut x hx') (@area_taylor_second_polynomial R m n P hP x)).
split.
- move=> x v.
  have h := multilinear_operator_bound
    (continuous_multilinear_norm_laws (hZ 2%N) (E 2%N x-D 2%N 0)) [ffun _ : 'I_2 => v].
  have hprod : (\prod_(i < 2) N ([ffun _ : 'I_2 => v] i)) = (N v)^+2.
    under eq_bigr do rewrite ffunE.
    by rewrite prodr_const card_ord.
  rewrite hprod linearB /= hPair in h.
  have hN0 := inner_norm_nonnegative hB v.
  have hle' := ler_wpM2r (exprn_ge0 2 hN0) (hClose x).
  have hh := le_trans h hle'.
  have hNeg := ler_norm (-(ev 2%N [ffun _ : 'I_2 => v] (E 2%N x)-(N v)^+2)).
  rewrite normrN in hNeg.
  rewrite mulrBl mul1r.
  lra.
move=> x.
have hb := @area_hessian_origin_norm_bound R m n (D 2%N 0) (hActual 2%N 0).
have h := real_seminorm_triangle hNz.1 (E 2%N x-D 2%N 0) (D 2%N 0).
rewrite subrK in h.
rewrite addrC; exact: le_trans h (lerD (hClose x) hb).
Qed.
End Modification.
