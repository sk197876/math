(** Kolasiński and Menne (2017), Lemma 3.1(1) and (2).
    Resolve the derivative of the tangent projector into
    its two off-diagonal blocks and pair each with the
    appropriate component. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP GrassmannHomogeneousSpace GrassmannSubspaces ModuleQuotient SubspaceCarrier EuclideanHomOperator NormDifferentialUP
  EuclideanSubmanifoldUP TangentConeUP.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector.
From KolasinskiMenne2017 Require Import ProjectionDerivativeBlocks ProjectionDerivativeSecondForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ProjectionDerivativePairing.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation Tan M z := (norm_tangent_cone N M z).

Lemma km_3_1_projector_differential_pairings (M U : set X) (F : X->H)
    (x : X) (D : Hom X H) (B : X->X->X) :
  @is_euclidean_submanifold R n m 2 M -> M x ->
  (forall z, M z -> U z -> F z = tau M z) ->
  has_norm_differential N ON U F x D -> @is_local_second_fundamental_form R n M x B ->
  (forall u v, Tan M x u -> Tan M x v -> B u v = D v u) /\
  forall u v w, P (D (tau M x u) v) w =
    P (B (tau M x u) (tau M x v)) w+P (B (tau M x u) (tau M x w)) v.
Proof.
move=> hM hx hAgree hD hB.
have hk : (1<=2)%N by [].
have hTU := @norm_domain_interior_member R X N (inner_norm_real_norm hP) U x (norm_differential_interior hD).
have hTx := hAgree x hx hTU.
pose T := F x.
have hRange z (hz:M z) (hzU:U z) w : Tan M z (F z w).
  have [_ [W [hW [hPmem _]]]] := @allard_finite_tangent_projector_specification R n m M 2%N z hk hM hz.
  rewrite hAgree // hW; exact: hPmem.
have hPerp z (hz:M z) (hzU:U z) v w (hw : Tan M z w) : P (v-F z v) w = 0.
  have [_ [W [hW [_ hPperp]]]] := @allard_finite_tangent_projector_specification R n m M 2%N z hk hM hz.
  by rewrite hAgree // (@hPperp v w) // -hW.
have hFix z (hz:M z) (hzU:U z) v (hv : Tan M z v) : F z v = v.
  have [_ [W [hW [hPmem hPperp]]]] := @allard_finite_tangent_projector_specification R n m M 2%N z hk hM hz.
  have hvW : grassmann_val W v by rewrite -hW.
  have hb : grassmann_val W (v-tau M z v) := subspace_sub hvW (hPmem v).
  have he := @grassmann_perpendicular_member_zero R X P hP m W _ hb (fun w hw=>@hPperp v w hw).
  rewrite hAgree //; apply/eqP; move/eqP: he; by rewrite subr_eq0 eq_sym.
have hSym z (hz:M z) (hzU:U z) v w : P (F z v) w = P v (F z w).
  have /eqP hv := @hPerp z hz hzU v (F z w) (hRange z hz hzU w).
  have /eqP hw := @hPerp z hz hzU w (F z v) (hRange z hz hzU v).
  move: hv hw; rewrite !(bilBl (inner_bilinear hP)) !subr_eq0=> /eqP hv /eqP hw.
  by rewrite (inner_symmetric hP (F z v) w) hw (inner_symmetric hP (F z w) (F z v)) hv.
have hIdem z (hz:M z) (hzU:U z) : hom_comp (F z) (F z) = F z.
  by apply: hom_ext=> v; rewrite hom_compE (hFix z hz hzU _ (hRange z hz hzU v)).
have hBlock u (hu:Tan M x u) :=
  @km_3_1_projector_derivative_blocks R n T (D u) (fun w=>hFix x hx hTU _ (hRange x hx hTU w))
    (@km_3_1_projector_derivative_idempotence R n M U F x D hx hD hIdem u hu).
have hNormal u (hu:Tan M x u) v (hv:Tan M x v) w (hw:Tan M x w) : P (D u v) w = 0.
  have hZero : T (D u v) = 0 by move: (hBlock u hu v).1; rewrite (hFix x hx hTU v hv).
  by rewrite -{1}(hFix x hx hTU w hw) -(hSym x hx hTU) hZero (bil0l (inner_bilinear hP)).
have hOne u v (hu:Tan M x u) (hv:Tan M x v) : B u v = D v u.
  exact (@km_3_1_second_form_projector_derivative R n m M U F x D B u v hM hx hD
    hRange (hFix x hx hTU) hB hu hv (hNormal v hv u hu)).
split=> // u v w.
change (P (D (tau M x u) v) w = P (B (tau M x u) (tau M x v)) w + P (B (tau M x u) (tau M x w)) v).
rewrite -hTx -/T.
have hT z : Tan M x (T z) := hRange x hx hTU z.
pose L := D (T u).
pose Np z := z-T z.
have hDsym := @km_3_1_projector_derivative_symmetric R n M U F x D hx hD hSym (T u) (hT u).
have hLN z : L (Np z) = T (L (Np z)) := (hBlock (T u) (hT u) z).2.
have hB' z : L (T z) = B (T u) (T z).
  have [hBs _ _ _] := hB.
  by rewrite /L -(hOne (T z) (T u) (hT z) (hT u)) hBs.
have hBperp z y : P (B (T u) (T z)) (T y) = 0.
  have [_ _ hBN _] := hB.
  rewrite (inner_symmetric hP); exact: hBN _ _ _ (hT u) (hT z) (hT y).
have hLNpair : P (L (Np v)) w = P (B (T u) (T w)) v.
  transitivity (P (L (Np v)) (T w)).
  - by rewrite {1}hLN (hSym x hx hTU).
  - rewrite (hDsym (Np v) (T w)) hB' (inner_symmetric hP (Np v)) /Np.
    by rewrite (bilBr (inner_bilinear hP)) hBperp subr0.
have hDecomp : T v+Np v = v by rewrite /Np addrC subrK.
change (P (L v) w = P (B (T u) (T v)) w+P (B (T u) (T w)) v).
by rewrite -{1}hDecomp (linD (hom_linear L)) (bilDl (inner_bilinear hP)) hB' hLNpair.
Qed.
End ProjectionDerivativePairing.
