(** MK2, Lemma 5.3(i). Positivity of the squared-distance Hessian
    on every nonconstant base segment gives a unique minimiser. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals lra ring topology normedtype derive.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  FiniteCoordinates EuclideanHomOperator HomSpaceTopology NormDifferentialUP
  NormDifferentialLinear ProductInnerDifferential NormOpenDomainLaws NormLinearIsometryInverse
  NormedCurveDerivativeUP InnerConvex InnerNearestUP OrthogonalMaps AdjointUP.
From MK2 Require Import ConvexGraphCoordinates ConvexGraphScalar ConvexGraphHessian.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ConvexGraphUniqueness.
Variables (R : realType) (n m k : nat).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation Z := (R_n R k).
Local Notation J := (Hom Y Z).
Local Notation P := (@euclidean_inner_product R n).
Local Notation B := (@euclidean_inner_product R m).
Local Notation Q := (@euclidean_inner_product R k).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation hQ := (@euclidean_inner_productP R k).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation NZ := (inner_norm hQ).
Local Notation hNY := (inner_norm_real_norm hB).
Local Notation hNZ := (inner_norm_real_norm hQ).
Local Notation OJ := (@euclidean_operator_norm R m k).
Local Notation hOJ := (@euclidean_operator_norm_is_norm R m k).

Theorem mk2_5_3_convex_graph_unique (C U : set Y) (v : Y -> Z)
    (D : Y -> J) (K : Y -> Hom Y J) (p : Hom X Y) (q : Hom X Z)
    (j : Hom Y X) (e : Hom Z X) (Delta : R) :
  is_orthogonal_map B P (hom_as_linear j) -> is_orthogonal_map Q P (hom_as_linear e) ->
  is_adjoint B P (hom_as_linear j) (hom_as_linear p) ->
  is_adjoint Q P (hom_as_linear e) (hom_as_linear q) ->
  (forall z, q z = 0 <-> range j z) -> is_inner_convex C -> C `<=` U -> 0<Delta ->
  (forall x, C x -> has_norm_differential NY NZ U v x (D x)) ->
  (forall x, C x -> has_norm_differential NY OJ U D x (K x)) ->
  (forall x, C x -> forall u w, NZ (K x u w)<=Delta*(NY u*NY w)) ->
  let W z := j z+e (v z) in let M := W @` C in
  forall y, (forall z, C z -> Delta*NZ (q y-v z)<1) ->
  let F z := N (y-W z)^+2 in
  (forall x z, C x -> C z -> x!=z -> forall t, 0<t<1 ->
    F ((1-t)*:x+t*:z)<(1-t)*F x+t*F z) /\
  (forall a b, is_inner_nearest hP y M a -> is_inner_nearest hP y M b -> a = b).
Proof.
move=> hj he hPj hQe hKer hCv hSub hDelta hD hK hJet W M y hClose F.
have [hjp heq hW hS hSq] := @mk2_orthogonal_graph_splitting R n m k p q j e hj he hPj hQe hKer.
have hFeet x : F x = NY (p y-x)^+2+NZ (q y-v x)^+2.
  rewrite /F hSq (linB (hom_linear p)) (linB (hom_linear q)) /W.
  by rewrite (hW v x).1 (hW v x).2.
have hStrict x z (hx : C x) (hz : C z) (hne : x!=z) t (ht : 0<t<1) :
    F ((1-t)*:x+t*:z)<(1-t)*F x+t*F z.
  pose u := z-x.
  pose l s : Y := x+s*:u.
  have hL s : l s = (1-s)*:x+s*:z.
    rewrite /l /u scalerBr scalerBl scale1r.
    by rewrite [s*:z-s*:x]addrC addrA.
  have hL0 : l 0 = x by rewrite /l scale0r addr0.
  have hL1 : l 1 = z by rewrite /l scale1r /u addrCA subrr addr0.
  have hLc s (hs : 0<=s<=1) : C (l s).
    by rewrite hL; exact: hCv x z hx hz s (andP hs).1 (andP hs).2.
  pose E := @HomMap R J Z (fun L=>L u) (introT (asboolP _) (hom_eval_linear u)).
  have hEB : norm_bounded_linear OJ NZ E.
    exists (NY u); split; first exact: inner_norm_nonnegative.
    move=> L; change (NZ (L u)<=NY u*OJ L); rewrite mulrC.
    exact: (@hom_operator_norm_bound R Y Z _ _ hB hQ m _ (@coordinate_basisP R m) L u).
  have hT1 s (hs : 0<=s<=1) : has_normed_curve_derivative NZ (fun a=>v (l a)) s (D (l s) u).
    exact: (@mk2_differential_along_line R Y Z NY NZ hNY hNZ U v (D (l s)) x u s (hD _ (hLc s hs))).
  have hT2 s (hs : 0<=s<=1) :
      has_normed_curve_derivative NZ (fun a=>D (l a) u) s (K (l s) u u).
    have hKE := @norm_differential_postcompose_linear R Y J Z NY OJ NZ hNY hOJ hNZ U D
      (l s) (K (l s)) E hEB (hK _ (hLc s hs)).
    have h := @mk2_differential_along_line R Y Z NY NZ hNY hNZ U (fun x=>E (D x))
      (hom_comp E (K (l s))) x u s hKE.
    by rewrite hom_compE in h.
  have hLine s : has_normed_curve_derivative NY l s u.
    move=> eps hEp; exists 1; split; first exact: ltr01.
    move=> h /andP [hh _].
    have hNE : h!=0 by move: hh; rewrite normr_gt0.
    have hDiff : l (s+h)-l s=h*:u by rewrite /l scalerDl addrA [x+s*:u+h*:u]addrC addrK.
    by rewrite hDiff scalerA mulVf // scale1r subrr inner_norm0.
  have hConstant s : has_normed_curve_derivative NY (fun _=>u) s 0.
    move=> eps hEp; exists 1; split; first exact: ltr01.
    by move=> h _; rewrite subrr scaler0 subrr inner_norm0.
  pose A (s:R) : R := NY (p y-l s)^+2+NZ (q y-v (l s))^+2.
  pose A1 (s:R) : R := -2*B (p y-l s) u + -2*Q (q y-v (l s)) (D (l s) u).
  pose A2 (s:R) : R := 2*NY u^+2+2*NZ (D (l s) u)^+2-2*Q (q y-v (l s)) (K (l s) u u).
  have hA (s:R) (hs : 0<=s<=1) : is_derive s 1 A (A1 s) /\ is_derive s 1 A1 (A2 s).
    have [h1 h2] := @mk2_squared_residual_curve_jet R Y B hB l (fun _=>u) (p y) s 0
      (hLine s) (hConstant s).
    have [h3 h4] := @mk2_squared_residual_curve_jet R Z Q hQ (fun a=>v (l a))
      (fun a=>D (l a) u) (q y) s (K (l s) u u) (hT1 s hs) (hT2 s hs).
    split; apply: mk2_actual_scalar_derivative.
    - exact: mk2_curve_derivative_add h1 h3.
    - have hd2 := mk2_curve_derivative_add h2 h4.
      rewrite (bil0r (inner_bilinear hB)) mulr0 subr0 in hd2.
      by rewrite /A2 addrA in hd2.
  have hPos s (hs : 0<s<1) : 0<A2 s.
    have hc := hLc s (introT andP (conj (ltW (andP hs).1) (ltW (andP hs).2))).
    have hNZ0 := inner_norm_nonnegative hQ (q y-v (l s)).
    have hQBound := le_trans (ler_norm _) (inner_cauchy hQ (q y-v (l s)) (K (l s) u u)).
    have hQQ := le_trans hQBound (ler_wpM2l hNZ0 (hJet _ hc u u)).
    have hu : u!=0 by rewrite /u subr_eq0 eq_sym.
    have hNu : 0<NY u by rewrite lt_neqAle inner_norm_nonnegative andbT eq_sym inner_norm_eq0.
    have hSqPos : 0<NY u^+2 by rewrite exprn_gt0.
    have hGap : 0<1-Delta*NZ (q y-v (l s)) by rewrite subr_gt0; exact: hClose _ hc.
    have hLower : 0<2*NY u^+2*(1-Delta*NZ (q y-v (l s))) by rewrite !mulr_gt0 // ltr0n.
    have hNorm0 := sqr_ge0 (NZ (D (l s) u)).
    rewrite /A2.
    have hQle : Q (q y-v (l s)) (K (l s) u u)<=Delta*NZ (q y-v (l s))*NY u^+2.
      have hE : NZ (q y-v (l s))*(Delta*(NY u*NY u)) = Delta*NZ (q y-v (l s))*NY u^+2.
        by rewrite expr2; ring.
      by rewrite hE in hQQ.
    nra.
  have hChord := @mk2_5_3_strict_scalar_chord R A A1 A2
    (fun s hs=>(hA s hs).1) (fun s hs=>(hA s hs).2) hPos t ht.
  have hAf s : A s = F (l s) by rewrite hFeet.
  by move: hChord; rewrite !hAf (hL t) hL0 hL1.
split; first exact hStrict.
move=> a b ha hb.
have [x hx hxa] := inner_nearest_member_law ha.
have [z hz hzb] := inner_nearest_member_law hb.
case: (eqVneq x z)=> [hEq|hne]; first by rewrite -hxa -hzb hEq.
have hMin : N (y-a) = N (y-b).
  apply/eqP; rewrite eq_le.
  by rewrite (inner_nearest_minimal_law ha (inner_nearest_member_law hb))
    (inner_nearest_minimal_law hb (inner_nearest_member_law ha)).
pose t := (1:R)/2.
have ht : 0<t<1 by apply/andP; split; rewrite /t ?divr_gt0 ?ltr_pdivrMr ?mul1r ?ltr0n ?ltr1n.
pose c := (1-t)*:x+t*:z.
have hc : C c := hCv x z hx hz t (ltW (andP ht).1) (ltW (andP ht).2).
have hm : M (W c) by exists c.
have hLe := inner_nearest_minimal_law ha hm.
have hEqualF : F x = F z by rewrite /F hxa hzb hMin.
have hLt := hStrict x z hx hz hne t ht.
change (is_true (F c<(1-t)*F x+t*F z)) in hLt.
rewrite -hEqualF -mulrDl subrK mul1r in hLt.
have hLeSq := lerXn2r 2%N (inner_norm_nonnegative hP _) (inner_norm_nonnegative hP _) hLe.
have hLeF : F x<=F c by rewrite /F hxa.
by move: (lt_le_trans hLt hLeF); rewrite ltxx.
Qed.
End ConvexGraphUniqueness.
