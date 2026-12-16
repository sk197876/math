(** MK2, Corollary 3.15. Transfer the straightening charts through
    the positive dilation and the initial translation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import TensorUP Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormDiffeomorphismUP NormDiffeomorphismComposition NormDiffeomorphismRestriction
  NormTranslationDiffeomorphism NormAffineDilationDifferentials
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  EuclideanSubmanifoldUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GeodesicAffineSubmanifold.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).

Lemma mk2_affine_dilation_submanifold (m k : nat) (M : set X) (c : X) (r : R) :
  0 < r -> @is_euclidean_submanifold R n m k M ->
  @is_euclidean_submanifold R n m k ((fun y : X => r*:y+c) @` M).
Proof.
move=> hr hM y [x hx <-].
pose L := r*:hom_of_linear (linear_id X).
pose K := r^-1*:hom_of_linear (linear_id X).
have hL z : L z=r*:z by rewrite /L hom_scaleE hom_of_linearE.
have hK z : K z=r^-1*:z by rewrite /K hom_scaleE hom_of_linearE.
have hKL : cancel L K by move=> z; rewrite hK hL scalerA mulVf ?(gt_eqF hr) // scale1r.
have hLK : cancel K L by move=> z; rewrite hL hK scalerA mulfV ?(gt_eqF hr) // scale1r.
have hBL : norm_bounded_linear N N L.
  exact: norm_differential_bounded (@norm_affine_dilation_differential R X N hN r 0 0).
have hBK : norm_bounded_linear N N K.
  exact: norm_differential_bounded (@norm_affine_dilation_differential R X N hN r^-1 0 0).
have hLinear := @norm_linear_diffeomorphism R X X N N hN hN L K k hBL hBK hKL hLK.
have hTranslate := norm_diffeomorphism_symmetric (@norm_translation_diffeomorphism R X N hN c k).
pose F (z : X) := L z+c.
pose G (z : X) := K (z-c).
have hFG : is_norm_diffeomorphism hN hN setT setT F G k.
  exact: (@norm_diffeomorphism_composition R X X X N N N hN hN hN
    setT setT setT L K (fun z=>z+c) (fun z=>z-c) k hLinear hTranslate).
have hF : F = (fun z : X => r*:z+c) by apply: funext=>z; rewrite /F hL.
rewrite -hF.
have FG : cancel F G by move=> z; rewrite /F /G addrK hKL.
have GF : cancel G F by move=> z; rewrite /F /G hLK subrK.
have [U [V [s [t [Z hChart]]]]] := hM x hx.
have hOriginal := submanifold_straightening_diffeomorphism hChart.
have hInt z (hz : U z) : norm_domain_interior N U z :=
  (@norm_class_continuous R X X N N hN hN U s k (norm_diffeomorphism_forward_class hOriginal) z hz).1.
pose W := fun z : X => True /\ U (G z).
have hG' := @norm_diffeomorphism_target_restriction R X X N N hN hN
  setT setT U G F k (norm_diffeomorphism_symmetric hFG) (fun _ _=>Logic.I) hInt.
pose S (z : X) := s (G z).
pose T (z : X) := F (t z).
have hChartD := @norm_diffeomorphism_composition R X X X N N N hN hN hN
  W U V G F s t k hG' hOriginal.
exists W,V,S,T,Z; constructor.
- have hUx := norm_domain_interior_member hN (submanifold_straightening_neighbourhood hChart).
  have hW : W (F x) by rewrite /W FG; split.
  exact: (@norm_class_continuous R X X N N hN hN W S k (norm_diffeomorphism_forward_class hChartD) (F x) hW).1.
- exact hChartD.
- rewrite -(submanifold_straightening_image hChart); apply/seteqP; split=> z.
  + move=> [w [[u hu <-] hW] <-]; exists u; last by rewrite /S FG.
    split=> //; by move: hW.2; rewrite FG.
  + move=> [u [hu huU] <-]; exists (F u); last by rewrite /S FG.
    split; first by exists u.
    by rewrite /W FG; split.
Qed.
End GeodesicAffineSubmanifold.
