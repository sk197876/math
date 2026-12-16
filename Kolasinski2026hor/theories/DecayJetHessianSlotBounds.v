(** Kolasiński, Lemma 10.5, equation (jc:Bbounds).
    Apply the chain estimate for weighted ordered partials to
    Hessian slots on a segment of gradients. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct ScalarInnerProduct
  InnerProductUP InnerNorm InnerMetric InnerConvex HilbertFormCompactness RealNormUP NormRegularity NormDifferentialUP
  NormHigherDifferential ContinuousMultilinearSealed PartialFunctionExtensionSealed
  HoOrderBound HoOrderJet HoIngredientBounds EllipticSystemForms EllipticSymbolOperator HolderConstant
  RegularityStatement SymmetricForms Hom RealPower Bilinear.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetHessianSlotBounds.
Variables (R : realType) (m : nat) (P : lmodType R) (CP : P -> P -> R).
Hypothesis PP : is_inner_product CP.
Local Notation X := (R_n R m).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation SP := (scalar_inner_productP R).
Local Notation NX := (inner_norm IP).
Local Notation NP := (inner_norm PP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GP := (inner_norm_real_norm PP).
Local Notation T := (inner_metric_space IP).
Local Notation TP := (inner_metric_space PP).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation ZG p := (@ContinuousMultilinear.space R p P R^o NP NS GP GS).
Local Notation evG p := (@ContinuousMultilinear.evaluation R p P R^o NP NS GP GS).
Local Notation ZNG p := (@ContinuousMultilinear.norm R p P R^o NP NS GP GS).
Local Notation hZG p := (@ContinuousMultilinear.laws R p P R^o NP NS GP GS).
Variables (V : set P) (G : P -> R^o) (Hess : P -> S_m P R^o 2).
Local Notation J p := (@PartialFunctionExtension.value P (ZG p)
  (@norm_higher_differential R P R^o NP NS GP GS (fun j => ZG j) (fun j => evG j)
    (fun j => ZNG j) (fun j => hZG j) V G p) 0).
Variables (U K : set X) (Z : set P) (psi : X -> P) (s delta : R).
Variables (N : nat) (b : 'I_N -> P) (c : 'I_N -> Hom P R^o).
Variables (n j : nat) (Bpsi Hpsi Smax : R) (alpha : nat -> R).
Local Notation ob := (fun q U' => ho_order_bound SP U K s delta q U').
Local Notation shape u v := (fun x => (elliptic_form_value (Hess (psi x)) u v : R^o)).

Theorem mk2_10_5_hessian_slot_order_bound (u v : P) :
  0 < s -> K `<=` U -> (forall x, U x -> norm_domain_interior NX U x) ->
  (forall z, z = \sum_(i < N) c i z *: b i) ->
  (forall i, NP (b i) <= 1) -> (forall i z, `|c i z| <= NP z) ->
  norm_class GP GS V G n -> norm_class GX GP U psi 1 -> (forall x, U x -> V (psi x)) ->
  Z `<=` V -> is_inner_convex Z -> (forall x, K x -> Z (psi x)) ->
  (forall p, 0 <= alpha p) -> (forall p z, (p <= n)%N -> Z z -> ZNG p (J p z) <= alpha p) ->
  is_holder_bound (K : set T) (psi : T -> TP) delta Hpsi ->
  0 <= Bpsi -> (forall i, ho_order_bound PP U K s delta j (regularity_partial PP U psi [::i]) (Bpsi/s)) ->
  (forall p, (p < n)%N -> alpha p + real_power s delta*(alpha p.+1*Hpsi) <= Smax) ->
  (j+2 < n)%N -> NP u <= 1 -> NP v <= 1 ->
  (forall z r t, V z -> Hess z [tuple r; t] = evG 2%N [ffun i => tnth [tuple r; t] i] (J 2%N z)) ->
  ob j (shape u v) (N%:R*(N%:R*(Smax*(1 + N%:R * 2^+j * Bpsi)^+j))).
Proof.
move=> s0 in_U open_U span unit_b bounded_c integrand smooth_psi range in_V convex inside alpha0 bounds
  holder B0 partials S_bound jn u1 v1 Hess_actual.
pose Cj := Smax*(1 + N%:R * 2^+j * Bpsi)^+j.
have card_bound i i' : ob j (shape (b i) (b i')) Cj.
  have cb l z : inner_norm SP (c l z) <= NP z by rewrite scalar_inner_normE; exact: bounded_c.
  have base := @ho_jet_family_order_bound R m P CP PP N c b span unit_b V G n integrand
    U psi smooth_psi range K Z s delta Hpsi alpha in_V convex inside alpha0 bounds holder
    cb s0 in_U open_U j Bpsi B0 partials Smax j 2%N [:: i; i'] S_bound (leqnSn j) jn.
  apply: (ho_order_bound_agree in_U _ base)=> x Ux.
  rewrite /ho_jet_family /elliptic_form_value Hess_actual; last exact: range.
  have same : [ffun z => tnth [tuple b i; b i'] z] = ho_jet_arguments b 2%N [:: i; i'].
    by apply/ffunP=> -[[|[|z]] z2] //; rewrite !ffunE.
  by rewrite same.
have Cj0 : 0 <= Cj.
  have n0 : (0 < n)%N := leq_ltn_trans (leq0n _) jn.
  have S0 : 0 <= Smax.
    apply: le_trans _ (S_bound 0%N n0).
    exact (addr_ge0 (alpha0 0%N) (mulr_ge0 (real_power_nonnegative _ _) (mulr_ge0 (alpha0 1%N) holder.1))).
  have base0 : 0 <= 1 + N%:R * 2^+j*Bpsi :=
    addr_ge0 ler01 (mulr_ge0 (mulr_ge0 (ler0n R N) (exprn_ge0 j (ler0n R 2))) B0).
  exact (mulr_ge0 S0 (exprn_ge0 j base0)).
have c_u i : `|c i u| <= 1 := le_trans (bounded_c i u) u1.
have c_v i : `|c i v| <= 1 := le_trans (bounded_c i v) v1.
have row i : ob j (fun x => \sum_(i' < N) c i' v *: shape (b i) (b i') x) (N%:R*Cj).
  have total := ho_order_bound_sum (index_enum 'I_N) s0 in_U open_U
    (fun i' => ho_order_bound_scale (c i' v) s0 in_U (card_bound i i')).
  exact: (ho_order_bound_le s0 total (ho_sum_abs_bound Cj0 c_v)).
have rows := ho_order_bound_sum (index_enum 'I_N) s0 in_U open_U
  (fun i => ho_order_bound_scale (c i u) s0 in_U (row i)).
have NC0 := mulr_ge0 (ler0n R N) Cj0.
apply: (ho_order_bound_agree in_U _ (ho_order_bound_le s0 rows (ho_sum_abs_bound NC0 c_u))).
move=> x Ux.
have bil := (elliptic_form_symmetric_bilinear (Hess (psi x))).1.
rewrite [in RHS](span u) [in RHS](span v) (bilinear_suml bil).
apply: eq_bigr=> i _; rewrite (bilZl bil) (bilinear_sumr bil).
congr (_ *: _); apply: eq_bigr=> i' _.
by rewrite (bilZr bil).
Qed.

End DecayJetHessianSlotBounds.
