(** Federer (1969), 4.2.26, p. 428, proof detail for "hence there exists
    X in F_(m,C)(U) such that lim_(Delta in r -> t+) M^nu(X - S_r) = 0
    and X satisfies the splitting conditions for A = E_t": if S_k
    witness that A_k splits T modulo nu, M^nu(X - S_k) -> 0 and
    ||T||^nu(A_k ~ A) + ||T||^nu(A ~ A_k) -> 0, then X witnesses that
    A splits T.  The same step serves the countable unions of the Borel
    family (p. 429).  Proof: |(||Y||^nu - ||Z||^nu)(B)| <= M^nu(Y - Z)
    by subadditivity (p. 428) and ||Y - Z||^nu(B) <= M^nu(Y - Z). *)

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
  MeasureSplit RadonMeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [nu_ereal_small_zero]: Federer 4.2.26, p. 428, "is small
    for r close to t"; supporting lemma: a nonnegative extended real
    number bounded by every e > 0 vanishes. *)
Lemma nu_ereal_small_zero (R:realType) (q : \bar R):(0<=q)%E->
  (forall e:R,0<e->(q<=e%:E)%E)->q=0%E.
Proof.
move=>hq he; apply/eqP; rewrite eq_le hq andbT.
by apply/lee_addgt0Pr=>e /he; rewrite add0e.
Qed.

Section NuSplitLimit.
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

(** Source for [nu_variation_close]: Federer 4.2.26, p. 428, used in
    "X satisfies the splitting conditions for A = E_t"; supporting
    lemma: ||Y||^nu(B) <= ||Z||^nu(B) + M^nu(Y - Z), from ||Z + (Y -
    Z)||^nu <= ||Z||^nu + ||Y - Z||^nu and ||Y - Z||^nu(U) = M^nu(Y -
    Z) (p. 427). *)
Lemma nu_variation_close m (Y Z:C m):
  GIF m Y->GIF m Z->(Mnu m Y< +oo)%E->(Mnu m Z< +oo)%E->
  forall B,(nuvar m Y B<=nuvar m Z B+Mnu m (Y-Z))%E.
Proof.
move=>hY hZ hMY hMZ B.
have hD:=nu_gif_sub hY hZ; have hMD:=nu_mass_sub_finite hY hZ hMY hMZ.
have hYZ:Z+(Y-Z)=Y by rewrite addrC subrK.
have:=nu_variation_subadditive hZ hD hMZ hMD B; rewrite hYZ=>h.
apply: (le_trans h); apply: leeD2l.
have [hm [_ ht]]:=nu_variation_total hD hMD; rewrite -ht.
exact: (measure_mono hm (subsetT B)).
Qed.

(** Source for [nu_split_witness_le]: Federer 4.2.26, p. 428, "||T||^nu
    = ||X||^nu + ||T - X||^nu"; supporting lemma: then ||X||^nu <=
    ||T||^nu and ||T - X||^nu <= ||T||^nu. *)
Lemma nu_split_witness_le m (A:set UT) (T X0:C m):
  GIF m T->(Mnu m T< +oo)%E->splitW m A T X0->
  forall B,(nuvar m X0 B<=nuvar m T B)%E/\(nuvar m (T-X0) B<=nuvar m T B)%E.
Proof.
move=>hT hMT [hX [hMX [hs _]]] B.
have [hm1 _]:=nu_variation_total hX hMX.
have [hm2 _]:=nu_variation_total (nu_gif_sub hT hX)
  (nu_mass_sub_finite hT hX hMT hMX).
rewrite hs; split; first exact: leeDl (measure_nonnegative hm2 B).
exact: leeDr (measure_nonnegative hm1 B).
Qed.

(** Source for [nu_split_limit]: Federer 4.2.26, p. 428, "there exists
    X in F_(m,C)(U) such that lim M^nu(X - S_r) = 0 and X satisfies the
    splitting conditions for A = E_t".  Supporting lemma (proof detail):
    witnesses S_k for sets A_k with M^nu(X - S_k) and ||T||^nu of the
    symmetric difference of A_k and A arbitrarily small give a witness
    X for A. *)
Lemma nu_split_limit m (T X0:C m) (A:set UT) (Ak:nat->set UT)
    (S:nat->C m):
  GIF m T->(Mnu m T< +oo)%E->GIF m X0->
  (forall k,splitW m (Ak k) T (S k))->
  (forall e:R,0<e->exists k,(Mnu m (X0-S k)<=e%:E)%E/\
    (nuvar m T (Ak k `\` A)<=e%:E)%E/\(nuvar m T (A `\` Ak k)<=e%:E)%E)->
  splitW m A T X0.
Proof.
move=>hT hMT hX hS hsmall.
have hSX k:GIF m (S k)/\(Mnu m (S k)< +oo)%E.
  by have [? [? _]]:=hS k.
have hMX:(Mnu m X0< +oo)%E.
  have [k [hk _]]:=hsmall 1 ltr01; have [hSk hMSk]:=hSX k.
  have hE:X0=S k+(X0-S k) by rewrite addrC subrK.
  rewrite hE; apply: le_lt_trans (@federer_4_2_26_mass_subadditive R h2 n U
    hU nu m _ _ hSk (nu_gif_sub hX hSk)) _.
  by apply: lte_add_pinfty=>//; exact: le_lt_trans hk (ltry _).
have hTX:=nu_gif_sub hT hX; have hMTX:=nu_mass_sub_finite hT hX hMT hMX.
have [hmX _]:=nu_variation_total hX hMX.
have [hmTX _]:=nu_variation_total hTX hMTX.
(* the two closeness estimates for the k chosen for e/2 *)
have hclose k B:(nuvar m X0 B<=nuvar m (S k) B+Mnu m (X0-S k))%E/\
    (nuvar m (T-X0) B<=nuvar m (T-S k) B+Mnu m (X0-S k))%E.
  have [hSk hMSk]:=hSX k.
  have hTS:=nu_gif_sub hT hSk; have hMTS:=nu_mass_sub_finite hT hSk hMT hMSk.
  split; first exact: nu_variation_close.
  have hTT:(T-X0)-(T-S k)= -(X0-S k) by rewrite !opprB addrC addrA subrK.
  have hMeq:Mnu m ((T-X0)-(T-S k))=Mnu m (X0-S k).
    by rewrite hTT nu_mass_negate.
  by rewrite -hMeq; exact: nu_variation_close.
have hhalf (e:R):0<e->((e/2)%:E+(e/2)%:E=e%:E)%E by rewrite -EFinD -splitr.
split=>//; split=>//; split.
  move=>B; apply/eqP; rewrite eq_le; apply/andP; split.
    have hXT:X0+(T-X0)=T by rewrite addrC subrK.
    by have:=nu_variation_subadditive hX hTX hMX hMTX B; rewrite hXT.
  apply/lee_addgt0Pr=>e he; have he2:0<e/2 by rewrite divr_gt0.
  have [k [hk _]]:=hsmall _ he2; have [h1 h2']:=hclose k B.
  apply: le_trans (leeD h1 h2') _; have [_ [_ [hsk _]]]:=hS k.
  rewrite hsk addeACA; apply: leeD2l; rewrite -(hhalf _ he).
  exact (leeD hk hk).
have [hcpl hin]:(nuvar m X0 (~` A)=0)%E/\(nuvar m (T-X0) A=0)%E.
  split; apply: nu_ereal_small_zero; try exact: measure_nonnegative.
    move=>e he; have he2:0<e/2 by rewrite divr_gt0.
    have [k [hk [hd _]]]:=hsmall _ he2; have [h1 _]:=hclose k (~` A).
    apply: (le_trans h1); rewrite -(hhalf _ he); apply: leeD hk.
    have [hSk hMSk]:=hSX k; have [hmS _]:=nu_variation_total hSk hMSk.
    have [_ [_ [_ [hc _]]]]:=hS k.
    apply: le_trans (measure_binary_cover hmS (A:=~` Ak k)
      (B:=Ak k `\` A) _) _.
      by move=>x hx; have [hk'|hk']:=pselect (Ak k x); [right|left].
    rewrite hc add0e; apply: le_trans hd.
    exact: (nu_split_witness_le hT hMT (hS k) _).1.
  move=>e he; have he2:0<e/2 by rewrite divr_gt0.
  have [k [hk [_ hd]]]:=hsmall _ he2; have [_ h1]:=hclose k A.
  apply: (le_trans h1); rewrite -(hhalf _ he); apply: leeD hk.
  have [hSk hMSk]:=hSX k.
  have [hmS _]:=nu_variation_total (nu_gif_sub hT hSk)
    (nu_mass_sub_finite hT hSk hMT hMSk).
  have [_ [_ [_ [_ hc]]]]:=hS k.
  apply: le_trans (measure_binary_cover hmS (A:=Ak k) (B:=A `\` Ak k) _) _.
    by move=>x hx; have [hk'|hk']:=pselect (Ak k x); [left|right].
  rewrite hc add0e; apply: le_trans hd.
  exact: (nu_split_witness_le hT hMT (hS k) _).2.
by split.
Qed.

End NuSplitLimit.
