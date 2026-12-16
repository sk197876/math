(** Menne (2013), Lemma 3.21, p. 742. Product estimates for the
    derivatives of the cutoff times the Taylor remainder, using the
    norm and normalization of the symmetric Leibniz rule. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals ereal.
From Federer Require Import Hom TensorUP GrassmannAbbreviations RealNormUP NormDifferentialUP
  NormRegularity NormHigherDifferentialUP NormHigherDifferentialUnique NormHigherSymmetricFormUP
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearSymmetricNorm
  SymmetricForms SymmetricOperatorNorm NormHigherLeibnizBound Bilinear ScalarCoefficients.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Product.
Variable R : realType.
Variable H : lmodType R.
Variable N : H -> R.
Hypothesis hN : is_real_norm N.
Local Notation NS := (fun t : R^o => `|t|).
Local Notation hNS := (scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o N NS hN hNS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o N NS hN hNS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o N NS hN hNS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o N NS hN hNS).

Lemma menne_taylor_multilinear_form_norm j (z : Z j) (p : S_m H R^o j) :
  (forall u, ev j u z = p [tuple u l | l<j]) ->
  symmetric_operator_norm hN.1 NS p = (ZN j z)%:E.
Proof.
move=> he; apply: (@continuous_multilinear_symmetric_norm R j H R^o (Z j) N NS
  hN hNS (ev j) (ZN j) (hZ j) z p)=> t.
have h := he [ffun l => tnth t l].
have ht : [tuple [ffun l => tnth t l] l | l<j] = t.
  by apply: eq_from_tnth=> l; rewrite tnth_mktuple ffunE.
by rewrite ht in h.
Qed.

(** Source for [menne_taylor_product_derivative_bound]: Menne (2013),
    Lemma 3.21, p. 742. The binomial sum bounds the actual derivative
    of the scalar product, in the multilinear operator norm. *)
Theorem menne_taylor_product_derivative_bound (f g : H -> R) k a
    (F G : forall j, Z j) (W : Z k) (U V : nat -> R) :
  norm_class hN hNS setT f k -> norm_class hN hNS setT g k ->
  (forall j, (j<=k)%N -> has_norm_higher_differential N ev ZN setT f j a (F j)) ->
  (forall j, (j<=k)%N -> has_norm_higher_differential N ev ZN setT g j a (G j)) ->
  (forall j, (j<=k)%N -> ZN j (F j) <= U j) ->
  (forall j, (j<=k)%N -> ZN j (G j) <= V j) ->
  has_norm_higher_differential N ev ZN setT (fun x => f x * g x) k a W ->
  ZN k W <= \sum_(j<k.+1) ('C(k,k-j))%:R * (U (k-j)%N * V j).
Proof.
move=> hf hg hF hG hU hV hW.
have form (q : H -> R) (D : forall j, Z j)
    (hD : forall j, (j<=k)%N -> has_norm_higher_differential N ev ZN setT q j a (D j)) :
    exists p : forall j, S_m H R^o j,
      forall j, (j<=k)%N ->
        forall u, ev j u (D j) = p j [tuple u l | l<j].
  have hex j : exists p : S_m H R^o j,
      (j<=k)%N -> forall u, ev j u (D j) = p [tuple u l | l<j].
    case: (boolP (j<=k)%N)=> hj; last by exists 0.
    have [p [z [hz hVal]]] := @norm_higher_differential_form_exists R H R^o N NS hN hNS
      Z ev ZN hZ setT q j a (D j) (hD j hj).
    exists p=> _.
    by rewrite (norm_higher_differential_unique hN hNS hZ (hD j hj) hz).
  exists (fun j => projT1 (cid (hex j)))=> j.
  exact: (projT2 (cid (hex j))).
have [phi hPhi] := form f F hF.
have [psi hPsi] := form g G hG.
have [eta [z [hz hEta]]] := @norm_higher_differential_form_exists R H R^o N NS hN hNS
  Z ev ZN hZ setT (fun x => f x*g x) k a W hW.
have hzW := norm_higher_differential_unique hN hNS hZ hz hW.
have hEtaW : forall u, ev k u W = eta [tuple u l | l<k] by rewrite -hzW.
have hmu (s t : R^o) : NS (s*t) <= NS s * NS t by rewrite normrM.
have hnorm :=
  @norm_higher_leibniz_form_bound R H R^o N NS hN hNS Z ev ZN hZ
  (fun s t => s*t) (@scalar_bilinear R) hmu
  setT f g k a phi psi U V k eta
  I hf hg
  (fun j hj => ex_intro _ (F j) (conj (hF j hj) (hPhi j hj)))
  (fun j hj => ex_intro _ (G j) (conj (hG j hj) (hPsi j hj))).
have hPU j (hj : (j<=k)%N) : (symmetric_operator_norm hN.1 NS (phi j) <= (U j)%:E)%E.
  by rewrite (menne_taylor_multilinear_form_norm (hPhi j hj)) lee_fin; exact: hU.
have hPV j (hj : (j<=k)%N) : (symmetric_operator_norm hN.1 NS (psi j) <= (V j)%:E)%E.
  by rewrite (menne_taylor_multilinear_form_norm (hPsi j hj)) lee_fin; exact: hV.
have h := hnorm hPU hPV (leqnn k) (ex_intro _ W (conj hW hEtaW)).
by rewrite (menne_taylor_multilinear_form_norm hEtaW) lee_fin in h.
Qed.
End Product.
