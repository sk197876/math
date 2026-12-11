(** Federer (1969), 5.4.11, p. 633. The exponential correction
    of an orthogonal frame on an open set. The same proof applies
    to every positive finite class. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom AlgebraUP Bilinear GrassmannAbbreviations EuclideanHomOperator
  RealNormUP NormDifferentialUP NormDifferentialLocal NormDifferentialLinear NormAffineFibreConstant
  NormRegularity NormRegularityOperations NormRegularityBilinear ProductInnerDifferential
  NormBoundedBilinearUP NormBilinearFixedMaps NormBilinearDifferentialAlgebra NormDifferentialBilinearProduct.
From Federer Require Import EuclideanEndomorphismAlgebra EuclideanEndomorphismExponential
  OsculatingFrameBlockCorrection OrthogonalFrameDerivativeSkew.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section OsculatingFrame.
Variables (R : realType) (n : nat).
Local Notation V := (R_n R n).
Local Notation A := (@euclidean_endomorphism_algebra R n).
Local Notation N := (@euclidean_operator_norm R n n).
Local Notation hN := (@euclidean_operator_norm_is_norm R n n).
Local Notation adj := (@euclidean_endomorphism_adjoint R n).
Local Notation mul := (alg_mul A).
Local Notation one := (alg_one A).
Local Notation hb := (alg_bilinear A).
Local Notation K := (@endomorphism_sandwich R n).
(** Source for [euclidean_orthogonal_endomorphism]:
    5.4.11, p. 633. The orthogonality of the original and corrected
    frames. This definition expresses orthogonality by the two adjoint
    inverse identities. *)
Definition euclidean_orthogonal_endomorphism (g : A) := mul (adj g) g=one /\ mul g (adj g)=one.

(** Source for [federer_5_4_11]:
    5.4.11, p. 633. The correction formula and last paragraph. Direct
    formalisation with arbitrary base point and orthogonal projection, and
    a single correction that preserves each regularity class of the
    original frame. *)
Theorem federer_5_4_11 :
  exists E : A -> A,
  forall (X : lmodType R) (NX : X -> R) (hNX : is_real_norm NX)
    (U : set X) (g : X -> A) (a : X) (L : Hom X A) (p : A),
    adj p=p -> mul p p=p ->
    (forall x,U x -> euclidean_orthogonal_endomorphism (g x)) ->
    has_norm_differential NX N U g a L ->
    exists (B : Hom X A) (f : X -> A) (M : Hom X A),
      (forall v, B v = osculating_frame_block_correction p (mul (adj (g a)) (L v))) /\
      (forall x, f x=mul (g x) (E (B (x-a)))) /\
      (forall k, norm_class hNX hN U g k -> norm_class hNX hN U f k) /\
      f a=g a /\
      (forall x,U x -> euclidean_orthogonal_endomorphism (f x)) /\
      (forall x,U x ->
        [set y : V | exists v : V, p v=v /\ g x v=y] =
        [set y : V | exists v : V, p v=v /\ f x v=y]) /\
      has_norm_differential NX N U f a M /\
      forall v, M v=L v+mul (g a) (B v) /\
        K p p (mul (adj (g a)) (M v))=0 /\
        K (one-p) (one-p) (mul (adj (g a)) (M v))=0.
Proof.
have [E [_ [hClassE [hE0 [hDiffE [_ [hAdjE [_ [hOrthE hCommE]]]]]]]]] :=
  @euclidean_endomorphism_exponential_exists R n.
exists E; move=> X NX hNX U g a L p hp hp2 hOrth hL.
have hMul := @euclidean_endomorphism_multiplication_bounded R n.
have hDomain := norm_differential_interior hL.
have ha := norm_domain_interior_member hNX hDomain.
have hSkew v := @differential_of_orthogonal_frame_skew R n X NX hNX U g a L
  (fun x hx=>(hOrth x hx).1) hL v.
pose lf x := norm_bilinear_left_fixed hb x.
pose rf x := norm_bilinear_right_fixed hb x.
have hlf x : norm_bounded_linear N N (lf x) := @norm_bilinear_left_fixed_bound R A A A N N N hN mul hb x hMul.
have hrf x : norm_bounded_linear N N (rf x) := @norm_bilinear_right_fixed_bound R A A A N N N hN mul hb x hMul.
pose c x := hom_comp (lf x) (rf x).
have hc x : norm_bounded_linear N N (c x) := norm_bounded_linear_compose (hrf x) (hlf x).
pose j := (-1:R) *: (c p+c (one-p)).
have hj : norm_bounded_linear N N j := norm_bounded_linear_scale hN (-1)
  (norm_bounded_linear_add hN (hc p) (hc (one-p))).
pose B := hom_comp j (hom_comp (lf (adj (g a))) L).
have hB := norm_bounded_linear_compose
  (norm_bounded_linear_compose (norm_differential_bounded hL) (hlf (adj (g a)))) hj.
have eB v : B v=osculating_frame_block_correction p (mul (adj (g a)) (L v)).
  by rewrite /B /j /c !hom_compE hom_scaleE hom_addE scaleN1r.
pose C x := B (x-a).
have eC x : C x = -B a+B x.
  change (hom_as_linear B (x-a) = -B a+B x).
  by rewrite linearB !hom_as_linearE addrC.
have eC0 : C a=0 by rewrite eC addNr.
pose f x := mul (g x) (E (C x)).
have eF0 : f a=g a by rewrite /f eC0 hE0 alg_unitr.
have hDiffC : has_norm_differential NX N U C a B.
  apply: (@norm_differential_domain_agreement R X A NX N hNX U (fun x => -B a+B x) C a B
    (fun x _ => esym (eC x))).
  exact: (@norm_differential_affine_left R X A NX N hNX hN U B (-B a) a hDomain hB).
have hDiffE' : has_norm_differential N N setT E (C a) (hom_of_linear (linear_id A)).
  by rewrite eC0.
have hDiffG := @norm_differential_compose_on R X A A NX N N hNX hN hN U setT
  C E a B (hom_of_linear (linear_id A)) (fun _ _=>I) hDiffC hDiffE'.
pose M := norm_bilinear_product_linear_term hb (g a) (E (C a)) L
  (hom_comp (hom_of_linear (linear_id A)) B).
have hDiffF : has_norm_differential NX N U f a M.
  apply: (@norm_differential_bilinear_product R X A A A NX N N N hNX hN hN hN
    mul hb 1 U g (fun x=>E (C x)) a L (hom_comp (hom_of_linear (linear_id A)) B) ler01 _ hL hDiffG).
  by move=> x y; rewrite mul1r; exact: euclidean_endomorphism_norm_product.
have hBprops v := @osculating_frame_block_correction_laws R n p (mul (adj (g a)) (L v)) hp hp2 (hSkew v).
have hSkw x : adj (C x) = -C x by rewrite /C eB; exact (hBprops (x-a)).1.
have hO x := hOrthE (C x) (hSkw x).
have hComm x : mul p (E (C x))=mul (E (C x)) p.
  apply: hCommE.
  rewrite /C eB; exact (hBprops (x-a)).2.1.
exists B,f,M; split; first exact eB.
split; first by [].
split.
- move=> k hg.
  have hOpen x (hx : U x) := (@norm_class_continuous R X A NX N hNX hN U g k hg x hx).1.
  have hCL := @norm_class_linear R X A NX N hNX hN U B k hOpen hB.
  have hCS := @norm_class_constant R X A NX N hNX hN U (-B a) k hOpen.
  have hC : norm_class hNX hN U C k.
    exact: (norm_class_domain_agreement (fun x _=>esym (eC x)) (norm_class_add hCS hCL)).
  have hComp := norm_class_compose_on (fun _ _=>I) hC (hClassE k).
  exact (@norm_class_bilinear R X A A A NX N N N hNX hN hN hN U g (fun x=>E (C x)) mul k hMul hg hComp).
split; first exact eF0.
split.
- move=> x hx.
  have [hOL hOR] := hOrth x hx.
  have [hEL hER] := hO x.
  rewrite /euclidean_orthogonal_endomorphism /f euclidean_endomorphism_adjoint_product.
  split.
  + by rewrite -!alg_assoc (alg_assoc (adj (g x)) (g x) (E (C x))) hOL alg_unitl hEL.
  + by rewrite -!alg_assoc (alg_assoc (E (C x)) (adj (E (C x))) (adj (g x))) hER alg_unitl hOR.
split.
- move=> x _.
  have eAd : mul p (adj (E (C x)))=mul (adj (E (C x))) p.
    have he := congr1 adj (hComm x).
    by rewrite !euclidean_endomorphism_adjoint_product hp in he; symmetry.
  have hMap v (hv : p v=v) : p (E (C x) v)=E (C x) v.
    have he := congr1 (fun H : A => H v) (hComm x).
    change (p (E (C x) v) = E (C x) (p v)) in he.
    by rewrite hv in he.
  have hInv v (hv : p v=v) : p (adj (E (C x)) v)=adj (E (C x)) v.
    have he := congr1 (fun H : A => H v) eAd.
    change (p (adj (E (C x)) v) = adj (E (C x)) (p v)) in he.
    by rewrite hv in he.
  apply/seteqP; split=> y [v [hv <-]].
  + exists (adj (E (C x)) v); split; first exact (hInv v hv).
    have he := congr1 (fun H : A => H v) (hO x).2.
    change (E (C x) (adj (E (C x)) v)=v) in he.
    change (g x (E (C x) (adj (E (C x)) v))=g x v).
    by rewrite he.
  + exists (E (C x) v); split; first exact (hMap v hv).
    by [].
split; first exact hDiffF.
move=> v.
have eM : M v=L v+mul (g a) (B v).
  change (mul (L v) (E (C a)) + mul (g a) (hom_comp (hom_of_linear (linear_id A)) B v) =
    L v + mul (g a) (B v)).
  by rewrite hom_compE hom_of_linearE eC0 hE0 alg_unitr.
split; first exact eM.
have eNorm : mul (adj (g a)) (M v)=mul (adj (g a)) (L v)+B v.
  by rewrite eM (bilDr hb) alg_assoc (hOrth a ha).1 alg_unitl.
rewrite eNorm eB.
exact (hBprops v).2.2.
Qed.
End OsculatingFrame.
