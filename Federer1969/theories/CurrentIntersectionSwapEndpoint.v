(** Federer (1969), 4.3.20, pp. 460–461. Interchanging the
    factors multiplies the pointwise intersection by
    (-1)^((n-k)(n-l)). The signed diagonal image determines it. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals topology ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  CurrentSpaces CurrentEvaluation CurrentPointEvaluation CurrentSupportGeometry CurrentSupportLinearUnion
  CurrentSupportExtensionality CurrentEuclideanLinearSmooth
  CurrentProperSupport CurrentProperSupportRestriction CurrentPushforwardSealed CurrentPushforwardCutoff CurrentCommonPushforwardCutoff
  CurrentLipschitzPushforwardSealed CurrentLipschitzPushforwardSmooth
  CurrentAmbientCartesianProduct CurrentDegreeTransport FlatCurrentsUP FlatCurrentUnion
  MapSliceDefinition MapSliceSmoothLimit CurrentIntersectionDefinition CurrentIntersectionMaps
  CurrentIntersectionSwapSlices CurrentIntersectionSigns.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionSwapEndpoint.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n k l d : nat.
Variable e : (k+l=d+n)%N.
Local Notation M := (n+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (N i) x).
Local Notation Range i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation C i j := (@current_space R h2 i (Full i) (hFull i) j).
Local Notation Loc i j := (@is_locally_flat_current R h2 i j (Full i) (hFull i)).
Local Notation Tr j b eb := (@current_degree_transport R h2 M (Full M) (hFull M) j b eb).
Local Notation g := (@current_intersection_diagonal R n).
Local Notation hg := (@current_euclidean_linear_smooth R n M g (Full n) (hFull n)).
Local Notation hL := (@map_slice_smooth_local_lipschitz R n M (Full n) g hg).
Local Notation SP := (@current_support R h2 n (Full n) (hFull n) d).
Local Notation Proper Q := (@is_current_proper_on_support R h2 n M d
  (Full n) (hFull n) (Full M) Q g (Range n)).
Local Notation Image Q hQ hp := (@CurrentLipschitzPushforward.value R h2 n M d
  (Full n) (Full M) (hFull n) (hFull M) g (Range n) hL Q hQ hp).
Local Notation sg j := ((-1:R)^+j).
Local Notation e' := (eq_trans (addnC l k) e).
Local Notation P S T := (Tr (k+l)%N (d+n)%N e (@current_ambient_cartesian_product R h2 n n k l S T)).
Local Notation Q T S := (Tr (l+k)%N (d+n)%N e' (@current_ambient_cartesian_product R h2 n n l k T S)).
Local Notation C1 := (sg ((n + k) * l)%N).
Local Notation C2 := (sg ((n + l) * k)%N).
Local Notation J := (sg (k * l + n)%N).
Local Notation Sign := (sg ((n + k) * (n + l))%N).

Local Lemma intersection_diagonal_scale (A : C n d) c (hA : Loc n d A) (hP : Proper A) :
  exists (hB : Loc n d (c*:A)) (hQ : Proper (c*:A)),
    Image (c*:A) hB hQ = c*:Image A hA hP.
Proof.
have h0 : Loc n d (0 : C n d) by move=> a; rewrite linear0; exact: flat_current_zero.
have hB : Loc n d (c*:A).
  have h := @locally_flat_current_linear_combination R h2 n d (Full n) (hFull n) c A 0 hA h0.
  by rewrite addr0 in h.
have hSub : SP (c*:A) `<=` SP A.
  have h := @current_support_linear_union R h2 n d (Full n) (hFull n) c A 0.
  rewrite addr0 in h.
  move=> x hx; case: (h x hx)=> // hx0.
  exfalso; exact: ((@current_empty_support_iff_zero R h2 n d (Full n) (hFull n) 0).2 erefl x hx0).
have hQ := @current_proper_smaller_support R h2 n M (Full n) (hFull n) (Full M)
  g (Range n) d d A (c*:A) hSub hP.
exists hB, hQ.
rewrite (@current_lipschitz_pushforward_smooth R h2 n M d (Full n) (Full M) (hFull n) (hFull M)
   g (Range n) hL hg A hA hP)
  (@current_lipschitz_pushforward_smooth R h2 n M d (Full n) (Full M) (hFull n) (hFull M)
   g (Range n) hL hg (c*:A) hB hQ).
apply: current_values_extensional=> phi.
have [gamma hPlateau] := @current_common_pushforward_cutoff R h2 n M d
  (Full n) (Full M) (hFull n) (hFull M) g (Range n) A A hP hP phi.
have hAValue := @current_pushforward_original_cutoff_formula R h2 n M d (Full n) (Full M)
  (hFull n) (hFull M) A g (Range n) hg hP phi gamma
  (fun x hx hPhi => hPlateau x (or_introl hx) hPhi).
have hBValue := @current_pushforward_original_cutoff_formula R h2 n M d (Full n) (Full M)
  (hFull n) (hFull M) (c*:A) g (Range n) hg hQ phi gamma
  (fun x hx hPhi => hPlateau x (or_introl (hSub x hx)) hPhi).
by rewrite hBValue !current_value_scale hAValue.
Qed.

(** Source for [federer_4_3_20_intersection_swap]: the signed
    interchange law in Federer 4.3.20, pp. 460–461. The
    exponent (n+k)(n+l) is parity-equivalent to (n-k)(n-l). *)
Theorem federer_4_3_20_intersection_swap (S : C n k) (T : C n l)
    (hP : Loc M (d+n) (P S T)) (hQ : Loc M (d+n) (Q T S)) (Z : C M d) (A : C n d) :
  @is_current_intersection R h2 n k l d e S T hP Z A ->
  @is_current_intersection R h2 n l k d e' T S hQ (J *: Z) (Sign *: A).
Proof.
move=> [hZ [hZL [hA [hG eA]]]].
split; first exact: (@current_intersection_swap_slices R h2 n k l d e S T hP hQ Z hZ hZL).
have h0 : Loc M d (0 : C M d) by move=> a; rewrite linear0; exact: flat_current_zero.
have hJ : Loc M d (J *: Z).
  have h := @locally_flat_current_linear_combination R h2 M d (Full M) (hFull M) J Z 0 hZL h0.
  by rewrite addr0 in h.
split; first exact hJ.
have [hB [hBProper hImage]] := @intersection_diagonal_scale A Sign hA hG.
exists hB, hBProper.
have eSign : Sign*C1 = C2*J.
  have eCombine : Sign = C1*J*C2.
    have eJ : J = sg (k * l)%N * sg n := exprD _ _ _.
    rewrite eJ mulrA.
    exact: (esym (@current_intersection_swap_sign R n k l)).
  have eC : C1 * C1 = 1 by rewrite -expr2 sqrr_sign.
  have eGroup (x y z : R) : (x*y*z)*x = (x*x)*(z*y) by ring.
  by rewrite eCombine eGroup eC mul1r.
by rewrite hImage eA !scalerA eSign.
Qed.
End CurrentIntersectionSwapEndpoint.
