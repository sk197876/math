(** Federer (1969), 4.2.26, p. 428, proof detail for "Moreover E_t
    splits T for every real number t, because if r, s in Delta with r >
    s > t, then M^nu(S_r - S_s) <= ... = ||T||^nu(E_r ~ E_s)": the
    estimate M^nu(X - X') <= ||T||^nu(A ~ A') for witnesses X, X' that
    the closed sets A' c A split T modulo nu.  It replaces Federer's
    computation through liminf M[R_i restricted (E_r ~ E_s)] by the
    splitting identities already proved. *)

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
  MeasureFiniteClosure RadonMeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuSplitDifference.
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

(** Source for [nu_radon_closed_measurable]: Federer 4.2.26, p. 428,
    "||T||^nu(E_r ~ E_s)": closed sets are measurable for the Radon
    measures ||Y||^nu (2.5, Borel sets).  Supporting lemma. *)
Lemma nu_radon_closed_measurable (mu:set UT->\bar R) (V:set UT):
  is_radon_measure mu->open (~` V)->measure_measurable mu V.
Proof.
move=>hr hV; rewrite -[V]setCK.
exact (measure_measurable_complement (radon_open_measurable hr hV)).
Qed.

(** Source for [nu_split_difference_mass]: Federer 4.2.26, p. 428,
    "M^nu(S_r - S_s) <= liminf M[R_i restricted (E_r ~ E_s)] = ... =
    ||T||^nu(E_r ~ E_s)".  Supporting lemma (proof detail): if X and X'
    witness that A and A' split T, A' c A closed relative to U, then
    M^nu(X - X') <= ||T||^nu(A ~ A'), because ||X - X'||^nu(A') <= ||T -
    X'||^nu(A') + ||T - X||^nu(A') = 0 and ||X - X'||^nu(U ~ A') <=
    ||X||^nu(U ~ A') + ||X'||^nu(U ~ A') = ||X||^nu(A ~ A') <=
    ||T||^nu(A ~ A'). *)
Lemma nu_split_difference_mass m (A A':set UT) (T X0 X1:C m):
  GIF m T->(Mnu m T< +oo)%E->open (~` A)->open (~` A')->A' `<=` A->
  splitW m A T X0->splitW m A' T X1->
  (Mnu m (X0-X1)<=nuvar m T (A `\` A'))%E.
Proof.
move=>hT hMT hA hA' hAA' [hX [hMX [hsX [hcX haX]]]]
  [hX' [hMX' [hsX' [hcX' haX']]]].
have hD:=nu_gif_sub hX hX'; have hMD:=nu_mass_sub_finite hX hX' hMX hMX'.
have [hmD [hrD htD]]:=nu_variation_total hD hMD.
have [hmX [hrX _]]:=nu_variation_total hX hMX.
have hTX:=nu_gif_sub hT hX; have hMTX:=nu_mass_sub_finite hT hX hMT hMX.
have hTX':=nu_gif_sub hT hX'.
have hMTX':=nu_mass_sub_finite hT hX' hMT hMX'.
have [hmTX _]:=nu_variation_total hTX hMTX.
have hneg (Y:C m):GIF m Y->GIF m (-Y).
  by move=>hY; have:=nu_gif_sub (nu_gif_sub hY hY) hY; rewrite subrr sub0r.
have hMN (Y:C m):(Mnu m Y< +oo)%E->(Mnu m (-Y)< +oo)%E.
  by rewrite nu_mass_negate.
rewrite -htD (nu_radon_closed_measurable hrD hA' setT) setTI setTD.
have h1:nuvar m (X0-X1) A'=0%E.
  apply/eqP; rewrite eq_le (measure_nonnegative hmD) andbT.
  have e:(T-X1)+-(T-X0)=X0-X1 by rewrite opprB addrC addrA subrK.
  have:=nu_variation_subadditive hTX' (hneg _ hTX) hMTX' (hMN _ hMTX) A'.
  rewrite e (nu_variation_negate hTX hMTX) haX'=>/le_trans; apply.
  rewrite add0e -haX; exact: (measure_mono hmTX hAA').
rewrite h1 add0e.
apply: le_trans (nu_variation_subadditive hX (hneg _ hX') hMX (hMN _ hMX')
  _) _.
rewrite (nu_variation_negate hX' hMX') hcX' adde0.
rewrite (nu_radon_closed_measurable hrX hA (~` A')).
have ->:nuvar m X0 (~` A' `\` A)=0%E.
  by apply: (measure_null_subset hmX _ hcX)=>x [].
rewrite adde0 setIC -setDE (hsX (A `\` A')) addeC.
exact: lee_paddl (measure_nonnegative hmTX _) (lexx _).
Qed.

End NuSplitDifference.
