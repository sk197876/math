(** Federer (1969), 4.2.26, p. 428, proof detail for "M^nu(S_r - S_s)
    ... is small for r close to t, hence there exists X in F_(m,C)(U)
    such that lim_(Delta in r -> t+) M^nu(X - S_r) = 0": a sequence S_k
    in F_(m,E)(U) with M^nu(S_k - S_j) <= 2^-j for j <= k has a limit X
    in F_(m,E')(U), E c Int E', with M^nu(X - S_k) <= 2^-k.  Proof:
    F^nu_E'(S_(k+1) - S_k) <= M^nu(S_(k+1) - S_k) (p. 427), completeness
    ([nu_flat_series_limit]) and the lower semicontinuity of M^nu
    relative to F^nu_E' (p. 427). *)

From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology
  num_normedtype normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentDomain CurrentSpaces
  CurrentMassSealed IntegralCurrentClassesUP IntegralCurrentAlgebra
  IntegralCurrentMonotone FlatChainsModNuSize FlatChainsModNuCongruence
  FlatChainsModNuInterior FlatChainsModNuMass FlatChainsModNuMassApprox
  FlatChainsModNuSublevelLimit FlatChainsModNuVariationNegate
  FlatChainsModNuSplit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [nu_geometric_partial_sum]: Federer 4.2.26, p. 428,
    supporting lemma for "M^nu(S_r - S_s) ... is small": the partial
    sums of sum_i 2^-i are at most 2. *)
Lemma nu_geometric_partial_sum (R:realType) N:
  \sum_(i<N) (2^-1:R)^+i<=2.
Proof.
have h N' : \sum_(i<N') (2^-1:R)^+i<=2-2*(2^-1:R)^+N'.
  elim: N'=>[|N' ih]; first by rewrite big_ord0 expr0; lra.
  rewrite big_ord_recr /=.
  have eq2:(2^-1:R)^+N'.+1=(2^-1:R)^+N'/2 by rewrite exprS mulrC.
  by rewrite eq2; lra.
apply: le_trans (h N) _; rewrite lerBlDr lerDl mulr_ge0 //.
Qed.

Section NuSplitCauchy.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable nu:nat.
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation Int A x:=(norm_domain_interior NX A x).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation IFIn E p T:=
  (@is_integral_flat_current_supported_in R h2 n U hU p E T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).

(** Source for [nu_mass_cauchy_limit]: Federer 4.2.26, p. 428, "hence
    there exists X in F_(m,C)(U) such that lim_(Delta in r -> t+)
    M^nu(X - S_r) = 0".  Supporting lemma (proof detail, the limit of an
    M^nu-Cauchy sequence with a common compact support set). *)
Lemma nu_mass_cauchy_limit (E E':Index) m (S:nat->C m):
  (forall x,smooth_compact_carrier E x->
    Int (smooth_compact_carrier E') x)->
  (forall k,IFIn E m (S k))->
  (forall j k,(j<=k)%N->(Mnu m (S k-S j)<=((2^-1:R)^+j)%:E)%E)->
  exists X0:C m,IFIn E' m X0/\
    forall k,(Mnu m (X0-S k)<=((2^-1:R)^+k)%:E)%E.
Proof.
move=>hEE' hS hC.
have hsub:smooth_compact_carrier E `<=` smooth_compact_carrier E'.
  by move=>x hx; exact: (norm_domain_interior_member hNX (hEE' x hx)).
have hIn (Y:C m):IFIn E m Y->IFIn E' m Y.
  exact: (@integral_flat_current_compact_monotone R h2 n U hU E E' hsub m Y).
have hD j k:IFIn E m (S k-S j).
  exact: integral_flat_current_subtract_supported.
have hFM j k:(j<=k)%N->(Fnu E' m (S k-S j)<=((2^-1:R)^+j)%:E)%E.
  move=>hjk; apply: le_trans (hC j k hjk).
  apply: (federer_4_2_26_mass_flat_le nu (ex_intro _ E (hD j k))).
  by move=>x hx; apply: hEE'; exact: (nu_flat_support_in (hD j k)).
have hB:exists B:R,forall N,
    (\sum_(i<N) Fnu E' m (S i.+1-S i)<=B%:E)%E.
  exists 2=>N; apply: (@le_trans _ _ (\sum_(i<N) ((2^-1:R)^+i)%:E)%E).
    by apply: lee_sum=>i _; exact: hFM i i.+1 (leqnSn i).
  by rewrite sumEFin lee_fin; exact: nu_geometric_partial_sum.
have [X0 [hX0 hlim]]:=nu_flat_series_limit (fun k=>hIn _ (hS k)) hB.
exists X0; split=>// k.
rewrite leNgt; apply/negP=>hlt.
have hXk:IFIn E' m (X0-S k).
  exact: integral_flat_current_subtract_supported hX0 (hIn _ (hS k)).
have [eta [heta hsc]]:=federer_4_2_26_mass_lower_semicontinuous hXk hlt.
have [N hN]:=hlim eta heta.
have hNk:(k<=maxn N k)%N by rewrite leq_maxr.
have hT':(Fnu E' m ((S (maxn N k)-S k)-(X0-S k))<eta%:E)%E.
  have ->:(S (maxn N k)-S k)-(X0-S k)= -(X0-S (maxn N k)).
    by rewrite !opprB addrA subrK.
  by rewrite nu_flat_size_opp; apply: hN; rewrite leq_maxl.
have:=hsc _ (hIn _ (hD k (maxn N k))) hT'.
by rewrite ltNge (hC k _ hNk).
Qed.

End NuSplitCauchy.
