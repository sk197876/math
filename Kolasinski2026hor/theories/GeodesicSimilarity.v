(** MK2, Corollary 3.15. A translation followed by a positive
    dilation preserves tangent directions and divides the second
    fundamental form by the dilation factor. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormMetric
  NormDifferentialUP NormDifferentialLocal NormDifferentialChain NormAffineDilationDifferentials
  GrassmannAbbreviations EuclideanInnerProduct InnerProductUP InnerNorm HilbertFormCompactness
  TangentConeUP TangentConeBasic TangentDifferentialImage.
From Allard Require Import AllardFiniteSecondFundamentalForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GeodesicSimilarity.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation Tan M x := (norm_tangent_cone N M x).
Local Notation form := (@is_local_second_fundamental_form R n).

Lemma mk2_affine_dilation_tangent (M : set X) (x c v : X) (r : R) : 0 < r ->
  Tan ((fun y : X => r*:y+c) @` M) (r*:x+c) v <-> Tan M x v.
Proof.
move=> hr.
have hri : 0 < r^-1 by rewrite invr_gt0.
pose F (y : X) := r*:y+c.
pose G (y : X) := r^-1*:y + (- r^-1)*:c.
have hGF : cancel F G.
  move=> y; rewrite /F /G scalerDr scalerA mulVf ?(gt_eqF hr) //.
  by rewrite scale1r scaleNr addrK.
have hImage (y : X) : (G @` ((F @` M) `&` setT)) y -> M y.
  move=> [z [[w hw <-] _] <-]; by rewrite hGF.
split.
- move=> hv.
  have hD := @norm_affine_dilation_differential R X N hN r^-1 ((- r^-1)*:c) (F x).
  have hT := @norm_differential_tangent_image R X X N N hN hN setT (F @` M) G (F x) _ hD v hv.
  rewrite hom_scaleE hom_of_linearE hGF in hT.
  have hvI := @norm_tangent_mono R X N _ M x hImage _ hT.
  have hV := @norm_tangent_nonnegative_scale R X N hN M x (r^-1*:v) r hvI (ltW hr).
  by rewrite scalerA mulfV ?(gt_eqF hr) // scale1r in hV.
- move=> hv.
  have hD := @norm_affine_dilation_differential R X N hN r c x.
  have hT := @norm_differential_tangent_image R X X N N hN hN setT M F x _ hD v hv.
  rewrite hom_scaleE hom_of_linearE in hT.
  have hSub : F @` (M `&` setT) `<=` F @` M.
    by move=> y [z [hz _] <-]; exists z.
  have hvR := @norm_tangent_mono R X N _ (F @` M) (F x) hSub _ hT.
  have hV := @norm_tangent_nonnegative_scale R X N hN (F @` M) (F x) (r*:v) r^-1 hvR
    (ltW hri).
  by rewrite scalerA mulVf ?(gt_eqF hr) // scale1r in hV.
Qed.

Lemma mk2_affine_dilation_second_fundamental_form (M : set X) (x c : X)
    (r : R) (b : X -> X -> X) : 0 < r -> form M x b ->
  form ((fun y : X => r*:y+c) @` M) (r*:x+c) (fun v w => r^-1*:b v w).
Proof.
move=> hr [hSym hLinear hNormal hDifferential].
pose F (y : X) := r*:y+c.
have hT (y v : X) : Tan (F @` M) (F y) v <-> Tan M y v :=
  @mk2_affine_dilation_tangent M y c v r hr.
split.
- by move=> v w /hT hv /hT hw; rewrite hSym.
- move=> s v v' w /hT hv /hT hv' /hT hw.
  rewrite (hLinear s v v' w hv hv' hw) scalerDr !scalerA.
  by rewrite [r^-1*s]mulrC.
- move=> v w u /hT hv /hT hw /hT hu.
  by rewrite (bilZr (inner_bilinear hP)) (hNormal v w u hv hw hu) scaler0.
move=> W G L v w hG hDG /hT hv /hT hw.
pose A := r*:hom_of_linear (linear_id X).
have hDF := @norm_affine_dilation_differential R X N hN r c x.
have hComp := norm_differential_chain hN hN hN hDF hDG.
have hTest y u : M y -> (True /\ W (F y)) -> Tan M y u -> P u (G (F y))=0.
  move=> hy hyW hu; apply: hG; first by exists y.
  - exact: hyW.2.
  - exact: (hT y u).2 hu.
have hPair := hDifferential _ _ _ v w hTest hComp hv hw.
change (P v (L (A w)) = -P (b v w) (G (F x))) in hPair.
rewrite /A hom_scaleE hom_of_linearE linearZ (bilZr (inner_bilinear hP)) in hPair.
rewrite (bilZl (inner_bilinear hP)) -mulrN.
by rewrite -hPair mulrA mulVf ?(gt_eqF hr) // mul1r.
Qed.
End GeodesicSimilarity.
