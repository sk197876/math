(** Federer (1969), 4.5.8, p. 481: the derivative bound
    "|r beta_j'(r)| <= 2 for r in R" of the cutoffs beta_j, and
    beta_j'(r) = 0 for |r| < j.
    The cutoffs are those of NormalTopCutoff.v, beta_j(r) = mu(r/j) for
    the scalar radial bump mu of 3.1.13.  The bump is Lipschitzian with
    some constant L (it is of class 1 with compact support), hence every
    derivative coefficient v of beta_j at r satisfies |v| <= L/j, v = 0
    off the annulus j <= |r| <= 2j, and |r v| <= 2L.  Divergence: the
    constant 2 of the book becomes 2L for the library bump; only the
    independence of j is used in 4.5.8. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormHigherCurveDerivativeUP ScalarCoefficients ContinuousMultilinearUP
  ContinuousMultilinearSealed NormClassHigherUP NormUnitBumpUP
  NormUnitBumpSealed NormRegularity NormRegularityOperations
  NormRegularityLinearMaps GrassmannAbbreviations EuclideanInnerProduct
  InnerNormUP InnerNorm HilbertFormCompactness FiniteCoordinates
  FiniteNormMetricCompactness LipschitzUP
  NormLocalLipschitzScalarProduct EuclideanLocalLipschitzCompactSupport
  NormalTopCutoff.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopCutoffBound.
Variable R : realType.
Local Notation NA := (fun t : R^o => `|t|).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation hB := (@normal_top_scalar_squared_bilinear R).
Local Notation mu :=
  (@NormUnitBump.value R R^o NA (fun s t : R^o => s * t) hNA hB).
Local Notation E1 := (R_n R 1).
Local Notation N1 := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hN1 := (inner_norm_real_norm (@euclidean_inner_productP R 1)).

(** Source for [normal_top_line_norm]: the Euclidean norm of R^1 is the
    absolute value of the coordinate, Federer 1.7.1, p. 28; used for the
    cutoffs of 4.5.8, p. 481.  Supporting lemma. *)
Lemma normal_top_line_norm (x : E1) : N1 x = `|x ord0|.
Proof.
have hL := inner_norm_laws (@euclidean_inner_productP R 1).
have h2 := inner_norm_square_law hL x.
rewrite /euclidean_inner_product big_ord1 in h2.
rewrite -(ger0_norm (inner_norm_nonnegative_law hL x)) -sqrtr_sqr.
by rewrite [inner_norm _ _ ^+ 2]h2 -expr2 sqrtr_sqr.
Qed.

(** Source for [normal_top_line_coordinate]: the coordinate map of
    R^1 onto the scalar line, a linear map; supporting lemma for 4.5.8,
    p. 481. *)
Definition normal_top_line_coordinate : Hom E1 R^o.
Proof.
apply: (@HomMap R E1 R^o (fun x : E1 => x ord0)).
by apply/asboolP=> c x y; rewrite /= !ffunE.
Defined.

(** Source for [normal_top_bump_lipschitz]: the radial bump mu of
    Federer 3.1.13, p. 224, on the scalar line is Lipschitzian, since it
    is of class 1 with support in [-2,2]; this bounds beta_j' in 4.5.8,
    p. 481.  Supplied proof detail. *)
Lemma normal_top_bump_lipschitz :
  exists L : R, 0 < L /\ forall s t, `|mu s - mu t| <= L * `|s - t|.
Proof.
pose F (x : E1) : R^o := mu (normal_top_line_coordinate x).
have hLin : norm_bounded_linear N1 NA normal_top_line_coordinate.
  exists 1; split; first exact: ler01.
  by move=> h; rewrite mul1r normal_top_line_norm.
have hF1 : norm_class hN1 hNA (fun _ => True) F 1.
  have hmu : norm_class hNA hNA (fun _ => True) mu 1.
    exact: (@NormUnitBump.smooth R R^o NA (fun s t : R^o => s * t) hNA hB
      _ _ _ (fun i => @ContinuousMultilinear.laws R i R^o R^o NA NA hNA hNA)).
  exact: (@norm_class_precompose_linear R E1 R^o R^o N1 NA NA hN1 hNA hNA
    (fun _ => True) mu normal_top_line_coordinate 1 hLin hmu).
pose C : set (real_norm_metric_space hN1) := [set x | N1 x <= 2].
have hC : compact C := @finite_norm_metric_ball_compact R E1 N1 hN1
  1%N (@coordinate_basis R 1%N) (@coordinate_basisP R 1%N) 2.
have hOff : forall x, ~ C x -> F x = 0.
  move=> x hx; rewrite /F; apply: (norm_unit_bump_outer
    (@NormUnitBump.laws R R^o NA (fun s t : R^o => s * t) hNA hB)).
  rewrite /= -normal_top_line_norm; apply: ltW.
  by rewrite ltNge; apply/negP.
have hLoc := @norm_class_one_locally_metric_lipschitz R E1 R^o N1 NA hN1
  hNA setT F ((@norm_class_firstP R E1 R^o N1 NA hN1 hNA setT F).1 hF1).
have [L [hL hLip]] := @euclidean_local_lipschitz_compact_support_global R
  1%N R^o NA hNA F C hC hOff hLoc.
exists L; split=> // s t.
have := hLip [ffun _ => s] [ffun _ => t].
by rewrite /F /= !ffunE normal_top_line_norm !ffunE.
Qed.

(** Source for [normal_top_profile_derivative_bound]: if f has derivative
    coefficient v at r and |f(r+h) - f(r)| <= K |h| for small h, then
    |v| <= K; the elementary estimate behind "|r beta_j'(r)| <= 2",
    Federer 4.5.8, p. 481.  Supporting lemma. *)
Lemma normal_top_profile_derivative_bound (f : R -> R) r v K d0 :
  has_norm_differential NA NA (fun _ => True) f r
    (@scalar_coefficient_linear_map R R^o v) ->
  0 < d0 -> (forall h, `|h| < d0 -> `|f (r + h) - f r| <= K * `|h|) ->
  `|v| <= K.
Proof.
move=> hD hd0 hK; apply/ler_addgt0Pr=> e he.
have [d [hd hR]] := norm_differential_remainder hD he.
pose h := Num.min d d0 / 2.
have hm : 0 < Num.min d d0 by rewrite lt_min hd hd0.
have hh : 0 < h by rewrite divr_gt0.
have hlt : `|h| < Num.min d d0.
  by rewrite gtr0_norm // ltr_pdivrMr // ltr_pMr // ltr1n.
have hmd : Num.min d d0 <= d by rewrite ge_min lexx.
have hmd0 : Num.min d d0 <= d0 by rewrite ge_min lexx orbT.
have hrem := hR h I (lt_le_trans hlt hmd).
have hinc := hK h (lt_le_trans hlt hmd0).
have hv : `|h * v| <= (K + e) * `|h|.
  have -> : h * v = (f (r + h) - f r) - (f (r + h) - f r - h * v).
    by rewrite opprB addrC subrK.
  rewrite mulrDl; apply: (le_trans (ler_normB _ _)).
  by apply: lerD.
by rewrite normrM mulrC ler_pM2r ?normr_gt0 ?gt_eqF in hv.
Qed.

(** Source for [normal_top_coefficient_constant]: a derivative
    coefficient vanishes where the function is locally constant; used
    for beta_j'(r) = 0 on |r| < j and on |r| > 2 j in the proof of
    Federer 4.5.8, p. 481.  Supporting lemma. *)
Lemma normal_top_coefficient_constant (f : R -> R) r v d0 :
  has_norm_differential NA NA (fun _ => True) f r
    (@scalar_coefficient_linear_map R R^o v) ->
  0 < d0 -> (forall h, `|h| < d0 -> f (r + h) = f r) -> v = 0.
Proof.
move=> hD hd0 hc; apply/normr0_eq0/eqP; rewrite eq_le normr_ge0 andbT.
apply: (normal_top_profile_derivative_bound hD hd0)=> h hh.
by rewrite hc // subrr normr0 mul0r.
Qed.

(** Source for [normal_top_cutoff_differential_bound]: "|r beta_j'(r)|
    <= 2 for r in R", Federer 4.5.8, p. 481, with a constant c
    independent of j and r in place of 2 (recorded divergence), together
    with beta_j'(r) = 0 for |r| < j and for |r| > 2 j, which the proof
    uses through the support of beta_j' in {r : |r| >= j}.  Direct
    formalisation for every derivative coefficient v of beta_j at r. *)
Lemma normal_top_cutoff_differential_bound :
  exists c : R, 0 <= c /\ forall j r v, (0 < j)%N ->
    has_norm_differential NA NA (fun _ => True) (normal_top_cutoff j) r
      (@scalar_coefficient_linear_map R R^o v) ->
    [/\ `|r * v| <= c, `|r| < j%:R -> v = 0 &
      2 * j%:R < `|r| -> v = 0].
Proof.
have [L [hL hLip]] := normal_top_bump_lipschitz.
exists (2 * L); split; first by rewrite mulr_ge0 ?ler0n ?ltW.
move=> j r v hj hD.
have hj0 : (0 : R) < j%:R by rewrite ltr0n.
have hin : `|r| < j%:R -> v = 0.
  move=> hr; apply: (normal_top_coefficient_constant hD (d0 := j%:R - `|r|)).
    by rewrite subr_gt0.
  move=> h hh; rewrite !normal_top_cutoff_inner //; first exact: ltW.
  have := ler_normD r h; move=> hle; lra.
have hout : 2 * j%:R < `|r| -> v = 0.
  move=> hr; apply: (normal_top_coefficient_constant hD
    (d0 := `|r| - 2 * j%:R)); first by rewrite subr_gt0.
  move=> h hh; rewrite !normal_top_cutoff_outer //; first exact: ltW.
  have := ler_normB (r + h) h; rewrite addrK => hle.
  apply: ltW; lra.
split=> //.
have [hr|hr] := leP `|r| (2 * j%:R); last by rewrite hout // mulr0 normr0
  mulr_ge0 ?ler0n ?ltW.
have hv : `|v| <= L * (j%:R)^-1.
  apply: (normal_top_profile_derivative_bound hD ltr01)=> h _.
  rewrite !normal_top_cutoff_bump mulrDl.
  apply: (le_trans (hLip _ _)).
  rewrite addrAC subrr add0r normrM normfV (ger0_norm (ltW hj0)).
  by rewrite [X in L * X]mulrC mulrA.
rewrite normrM; apply: (le_trans (ler_pM (normr_ge0 _) (normr_ge0 _) hr hv)).
rewrite -mulrA [j%:R * _]mulrC -mulrA (mulVf (lt0r_neq0 hj0)) mulr1.
exact: lexx.
Qed.

End NormalTopCutoffBound.
