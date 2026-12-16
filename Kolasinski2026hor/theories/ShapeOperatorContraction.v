(** MK2, §2 and Lemma 3.2(2). The bilinear norm of the second
    fundamental form bounds the shape operator. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals constructive_ereal ereal lra.
From Federer Require Import TensorUP Bilinear Hom ModuleQuotient GrassmannAbbreviations
  GrassmannSubspaces SubspaceCarrier RealNormUP NormBoundedBilinearUP NormFiniteBilinearBound
  EuclideanInnerProduct InnerProductUP InnerProductRestriction InnerRestrictedNorm
  InnerNorm InnerNormInequalities InnerNormalization HilbertFormCompactness.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section ShapeOperatorContraction.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).

(** Source for [mk2_second_fundamental_form_norm]: MK2, §2, the
    bilinear norm convention immediately following the definition of the
    normal bundle. Include zero in the index set for the zero plane. *)
Definition mk2_second_fundamental_form_norm (T : set X) (b : X -> X -> X) : \bar R :=
  ereal_sup [set s | s = 0%E \/ exists t u, T t /\ T u /\ N t = 1%R /\ N u = 1%R /\ s=(N (b t u))%:E].

(** Source for [mk2_second_fundamental_form_norm_finite]: MK2,
    §2, the bilinear norm on the tangent plane. Finite-dimensional
    boundedness shows the printed supremum is a real number. *)
Lemma mk2_second_fundamental_form_norm_finite m (T : G X m) (b : X -> X -> X) :
  bilinear (fun (t u : subspace_space (grassmann_val T)) => b (subspace_val t) (subspace_val u)) ->
  mk2_second_fundamental_form_norm (grassmann_val T) b \is a fin_num.
Proof.
move=> hb.
pose V := subspace_space (grassmann_val T).
pose hV := @restricted_inner_productP R X P hP (grassmann_val T).
pose NV := inner_norm hV.
pose hNV := inner_norm_real_norm hV.
pose B := fun (t u : V)=>b (subspace_val t) (subspace_val u).
have [e he] := grassmann_proof T.
have [_ [C [hC hBound]]] := @norm_finite_bilinear_bounded R V V X NV NV N
  hNV hNV (inner_norm_real_norm hP) m m e e he he B hb.
have h0 : (0 <= mk2_second_fundamental_form_norm (grassmann_val T) b)%E.
  apply: ereal_sup_ubound; by left.
have hUp : (mk2_second_fundamental_form_norm (grassmann_val T) b <= C%:E)%E.
  apply: ge_ereal_sup=> x [->|[t [u [ht [hu [htN [huN ->]]]]]]]; first by rewrite lee_fin.
  have heq := hBound (subspace_lift ht) (subspace_lift hu).
  rewrite /B /NV !restricted_inner_normE !subspace_liftE htN huN !mulr1 in heq.
  by rewrite lee_fin.
rewrite (ge0_fin_numE h0).
exact: le_lt_trans hUp (ltry _).
Qed.

(** Source for [mk2_shape_operator_strict_contraction]: MK2, 3.2(2),
    the estimate of the norm of Q_a(v) by the bilinear norm of b(M,a)
    and |v|. Test the defining pairing in the direction of Q_a(v)t. *)
Lemma mk2_shape_operator_strict_contraction (T : subspace X) (b : X -> X -> X)
    (Q : Hom X X) (v : X) :
  (forall t,T t -> T (Q t)) ->
  (forall t u,T t -> T u -> P (Q t) u = P (b t u) v) ->
  (mk2_second_fundamental_form_norm T b * (N v)%:E < 1)%E ->
  forall t,T t -> t != 0%R -> (N (Q t) < N t)%R.
Proof.
move=> hQT hQ hsmall t ht ht0.
have htP : (0 < N t)%R by rewrite inner_norm_gt0.
case: (eqVneq (Q t) 0%R)=> [->|hq0]; first by rewrite inner_norm0.
pose c := inner_normalize hP t.
pose d := inner_normalize hP (Q t).
have hc : T c := subspace_scale _ ht.
have hd : T d := subspace_scale _ (hQT t ht).
have hcN : N c = 1%R := inner_normalize_norm hP ht0.
have hdN : N d = 1%R := inner_normalize_norm hP hq0.
have hSup : ((N (b c d))%:E <= mk2_second_fundamental_form_norm T b)%E.
  apply: ereal_sup_ubound; right; exists c,d; by repeat split.
have hProd : ((N (b c d) * N v)%R)%:E < 1%E.
  rewrite EFinM.
  apply: le_lt_trans _ hsmall.
  apply: lee_wpmul2r hSup; rewrite lee_fin; exact: inner_norm_nonnegative.
have hlt : (P (Q c) d < 1)%R.
  rewrite (hQ c d hc hd).
  apply: le_lt_trans (inner_cauchy_upper hP (b c d) v) _.
  by move: hProd; rewrite lte_fin.
have hOne : P d d = 1%R := inner_normalize_square hP hq0.
have hTc : (N t *: c)%R = t := inner_normalizeK hP ht0.
have hQd : (N (Q t) *: d)%R = Q t := inner_normalizeK hP hq0.
have he : N (Q t) = (N t * P (Q c) d)%R.
  have heq : P (Q t) d = N (Q t).
    rewrite -{1}hQd (bilZl (inner_bilinear hP)) hOne.
    exact: mulr1.
  rewrite -heq.
  have hSc : Q (N t *: c)%R = (N t *: Q c)%R.
    exact (linZ (hom_linear Q) (N t) c).
  by rewrite -{1}hTc hSc (bilZl (inner_bilinear hP)).
by rewrite he -[X in (_ < X)%R]mulr1 (ltr_pM2l htP).
Qed.
End ShapeOperatorContraction.
