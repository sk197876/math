(** Federer (1969), 4.2.26, pp. 428-429: "Furthermore one readily
    verifies that the class {A: A c U, A splits every T in F_m(U) with
    M^nu(T) < oo} is a Borel family with respect to U; for instance if
    A and B belong to this class one can choose X as above, choose Y in
    F_m(U) with M^nu(Y) < oo and ||T - X||^nu = ||Y||^nu + ||T - X -
    Y||^nu, ||Y||^nu(U ~ B) = 0 = ||T - X - Y||^nu(B), hence infer X + Y
    in F_m(U) with M^nu(X + Y) < oo and ... ||T - X - Y||^nu(A u B) = 0".
    Proved here: the closure of the splitting relation under
    complements ([nu_split_complement]) and finite unions
    ([federer_4_2_26_split_union]), and the corresponding algebra
    properties of the class ([federer_4_2_26_split_class_algebra]). *)

From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology
  num_normedtype normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentDomain CurrentSpaces
  CurrentMassSealed IntegralCurrentClassesUP FlatChainsModNuSize
  FlatChainsModNuCongruence FlatChainsModNuMass FlatChainsModNuVariationNegate
  FlatChainsModNuSplit.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostBasic
  RadonMeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuSplitAlgebra.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable nu:nat.
Local Notation UT:=(current_domain R n U).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation nuvar p Y:=(@nu_variation R h2 n U hU nu p Y).
Local Notation splitW p A T X0:=(@nu_split_witness R h2 n U hU nu p A T X0).
Local Notation splits p A T:=(@nu_splits R h2 n U hU nu p A T).

(** Source for [nu_gif_neg]: Federer 4.2.26, p. 429, "Y in F_m(U)",
    "X + Y in F_m(U)"; supporting lemma: F_m(U) is closed under
    negation (4.1.24). *)
Lemma nu_gif_neg m (Y:C m):GIF m Y->GIF m (-Y).
Proof.
by move=>hY; have:=nu_gif_sub (nu_gif_sub hY hY) hY; rewrite subrr sub0r.
Qed.

(** Source for [nu_split_complement]: Federer 4.2.26, p. 428, "the class
    ... is a Borel family": if X witnesses that A splits T modulo nu,
    then T - X witnesses that U ~ A splits T.  Supporting lemma (the
    defining conditions are symmetric in X and T - X). *)
Lemma nu_split_complement m (A:set UT) (T X0:C m):
  GIF m T->(Mnu m T< +oo)%E->splitW m A T X0->splitW m (~` A) T (T-X0).
Proof.
move=>hT hMT [hX [hMX [hs [hc ha]]]].
split; first exact: nu_gif_sub.
split; first exact: nu_mass_sub_finite.
split; last by rewrite subKr setCK.
by move=>B; rewrite subKr addeC.
Qed.

(** Source for [federer_4_2_26_split_union]: Federer 4.2.26, p. 429, "if
    A and B belong to this class one can choose X as above, choose Y in
    F_m(U) with M^nu(Y) < oo and ||T - X||^nu = ||Y||^nu + ||T - X -
    Y||^nu, ||Y||^nu(U ~ B) = 0 = ||T - X - Y||^nu(B), hence infer X + Y
    in F_m(U) with M^nu(X + Y) < oo and ||T||^nu = ||X||^nu + ||Y||^nu
    + ||T - X - Y||^nu >= ||X + Y||^nu + ||T - X - Y||^nu >= ||T||^nu,
    ||X + Y||^nu[U ~ (A u B)] <= ||X||^nu(U ~ A) + ||Y||^nu(U ~ B) = 0,
    ||T - X - Y||^nu(A u B) = ||T - X - Y||^nu(A ~ B) <= ||T - X||^nu(A)
    + ||Y||^nu(A ~ B) = 0".  Direct formalisation. *)
Theorem federer_4_2_26_split_union m (A B:set UT) (T X0 Y0:C m):
  GIF m T->(Mnu m T< +oo)%E->splitW m A T X0->splitW m B (T-X0) Y0->
  splitW m (A `|` B) T (X0+Y0).
Proof.
move=>hT hMT [hX [hMX [hsX [hcX haX]]]] [hY [hMY [hsY [hcY haY]]]].
have hTX:=nu_gif_sub hT hX; have hMTX:=nu_mass_sub_finite hT hX hMT hMX.
have hNY:=nu_gif_neg hY.
have hMNY:(Mnu m (-Y0)< +oo)%E by rewrite nu_mass_negate.
have hXY:GIF m (X0+Y0) by have:=nu_gif_sub hX hNY; rewrite opprK.
have hMXY:(Mnu m (X0+Y0)< +oo)%E.
  by have:=nu_mass_sub_finite hX hNY hMX hMNY; rewrite opprK.
have eD:T-(X0+Y0)=T-X0-Y0 by rewrite opprD addrA.
have hD:=nu_gif_sub hTX hY; have hMD:=nu_mass_sub_finite hTX hY hMTX hMY.
have [hmX _]:=nu_variation_total hX hMX.
have [hmY _]:=nu_variation_total hY hMY.
have [hmD _]:=nu_variation_total hD hMD.
have [hmTX _]:=nu_variation_total hTX hMTX.
split=>//; split=>//; rewrite eD; split.
  move=>C0; apply/eqP; rewrite eq_le; apply/andP; split.
    have e:X0+Y0+(T-X0-Y0)=T by rewrite -eD addrC subrK.
    by have:=nu_variation_subadditive hXY hD hMXY hMD C0; rewrite e.
  rewrite (hsX C0) (hsY C0) addeA; apply: leeD=>//.
  exact: nu_variation_subadditive.
split.
  apply/eqP; rewrite eq_le (measure_nonnegative (nu_variation_total hXY
    hMXY).1) andbT.
  apply: le_trans (nu_variation_subadditive hX hY hMX hMY _) _.
  rewrite -[0%E]adde0; apply: leeD.
    by rewrite -hcX; apply: (measure_mono hmX)=>x hx hA; apply: hx; left.
  by rewrite -hcY; apply: (measure_mono hmY)=>x hx hB; apply: hx; right.
have hAB:nuvar m (T-X0-Y0) (A `\` B)=0%E.
  apply/eqP; rewrite eq_le (measure_nonnegative hmD) andbT.
  apply: le_trans (nu_variation_subadditive hTX hNY hMTX hMNY _) _.
  rewrite (nu_variation_negate hY hMY) -[0%E]adde0; apply: leeD.
    by rewrite -haX; apply: (measure_mono hmTX)=>x [].
  by rewrite -hcY; apply: (measure_mono hmY)=>x [].
apply: (measure_null_subset hmD (B:=(A `\` B) `|` B)).
  move=>x [hx|hx]; last by right.
  by have [hb|hb]:=pselect (B x); [right|left].
by apply: (measure_null_union hmD); [exact: hAB|exact: haY].
Qed.

(** Source for [nu_split_class]: Federer 4.2.26, pp. 428-429, "the class
    {A: A c U, A splits every T in F_m(U) with M^nu(T) < oo}".
    Definition (subsets of U as subsets of the subtype UT). *)
Definition nu_split_class m:set (set UT):=
  [set A|forall T:C m,GIF m T->(Mnu m T< +oo)%E->splits m A T].

(** Source for [federer_4_2_26_split_class_algebra]: Federer 4.2.26,
    p. 429, "is a Borel family with respect to U; for instance if A and
    B belong to this class ...".  Direct formalisation of the closure
    of the class under complements and finite unions (the closure under
    countable unions is not proved here). *)
Theorem federer_4_2_26_split_class_algebra m:
  (forall A,nu_split_class m A->nu_split_class m (~` A))/\
  (forall A B,nu_split_class m A->nu_split_class m B->
    nu_split_class m (A `|` B)).
Proof.
split.
  move=>A hA T hT hMT; have [X0 hX0]:=hA T hT hMT.
  by exists (T-X0); exact: nu_split_complement.
move=>A B hA hB T hT hMT; have [X0 hX0]:=hA T hT hMT.
have [Y0 hY0]:=hB (T-X0) (nu_gif_sub hT hX0.1)
  (nu_mass_sub_finite hT hX0.1 hMT hX0.2.1).
by exists (X0+Y0); exact: federer_4_2_26_split_union.
Qed.

End NuSplitAlgebra.
