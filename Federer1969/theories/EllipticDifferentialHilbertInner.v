(** Federer (1969), 5.2.5, pp. 538–539, a normalized Hilbert
    target for the higher derivative, using the coordinates of
    1.10.6, p. 49. *)
From mathcomp Require Import all_boot all_order all_algebra reals ring.
From Federer Require Import Hom LinearGroupTopology InnerProductUP InnerNorm
  InnerProductLaws InnerNormalization Bilinear TensorFamilyBasis LinearBasis OrthonormalFamilies
  RealNormUP HilbertFormCompactness NormDifferentialUP ContinuousMultilinearUP ContinuousMultilinearNorm
  SobolevHilbertDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [elliptic_differential_hilbert_inner_exists]:
    the range of D^q f in the application of 5.2.4 in
    Federer 5.2.5, p. 539, can be given the normalized
    coordinate-word inner product from 1.10.6, p. 49.
    The identity from the operator-norm presentation is
    bounded. Only its Hilbert length and bound are specified. *)
Theorem elliptic_differential_hilbert_inner_exists (R : realType)
    (X Y Z : lmodType R) (B : X -> X -> R) (C : Y -> Y -> R)
    (hB : is_inner_product B) (hC : is_inner_product C)
    m q (e : 'I_m -> X) (he : is_basis e) (hOrth : orthonormal_family B e)
    (ev : {ffun 'I_q -> X} -> Hom Z Y) (NZ : Z -> R) :
  is_continuous_multilinear_space (inner_norm hB) (inner_norm hC) ev NZ ->
  exists (H : Z -> Z -> R) (hH : is_inner_product H),
    (forall z, inner_norm hH z = sobolev_hilbert_differential_length hC e ev z) /\
    norm_bounded_linear NZ (inner_norm hH) (hom_identity Z).
Proof.
move=> hZ.
pose I := [the finType of {ffun 'I_q -> 'I_m}].
pose E (s : I) := [ffun i => e (s i)].
pose v (s : I) (z : Z) := ev (E s) z.
pose a := ((q`!)%:R : R)^-1.
have ha : 0 < a by rewrite /a invr_gt0 ltr0n fact_gt0.
pose H (z w : Z) := a * \sum_(s : I) C (v s z) (v s w).
have hL (s : I) b (z w : Z) : v s (b *: z + w) = b *: v s z + v s w.
  by rewrite /v linearP.
have h0 (s : I) : v s (0 : Z) = 0 by rewrite /v linear0.
have hDetermines z : (forall s : I, v s z = 0) -> z = 0.
  move=>hz; apply: (continuous_multilinear_extensional hZ)=> u; rewrite linear0.
  apply: (@multilinear_basis_induction R q (fun _ : 'I_q => X)
    (fun _ : 'I_q => [the choiceType of 'I_m]) (fun _=>e) (fun _=>he) Y
    (fun x => ev x z) (continuous_multilinear_evaluation hZ z) (fun y => y=0)).
  - reflexivity.
  - by move=> x y -> ->; rewrite addr0.
  - by move=> b x ->; rewrite scaler0.
  - exact: hz.
have hPos z : 0 <= H z z.
  rewrite /H; apply: mulr_ge0 (ltW ha) _.
  apply: sumr_ge0=> s _.
  exact (inner_nonnegative hC (v s z)).
have hEq0 z : (H z z == 0) = (z == 0).
  apply/eqP/eqP.
  - move=> hHz.
    have hSum : (\sum_(s : I) C (v s z) (v s z)) = 0.
      have hMultiply : a * (\sum_(s : I) C (v s z) (v s z)) = a * 0.
        transitivity (H z z); first by [].
        by rewrite hHz mulr0.
      exact (mulfI (lt0r_neq0 ha) hMultiply).
    apply: hDetermines=> s.
    have hTerm := (@psumr_eq0P R I predT (fun t => C (v t z) (v t z))
      (fun t _ => inner_nonnegative hC _) hSum s isT).
    apply/eqP; by rewrite -(inner_self_eq0 hC) hTerm.
  - move=> ->.
    have hSum0 : (\sum_(s : I) C (v s 0) (v s 0)) = 0.
      by apply: big1=>s _; rewrite h0 (bil0l (inner_bilinear hC)).
    by rewrite /H hSum0 mulr0.
have hH : is_inner_product H.
  constructor.
  - split.
    + move=> y b z w.
      change (H (b *: z + w) y = b * H z y + H w y).
      have he' :
          (\sum_(s : I) C (v s (b *: z + w)) (v s y)) =
          \sum_(s : I) (b * C (v s z) (v s y) + C (v s w) (v s y)).
        apply: eq_bigr=> s _; rewrite hL.
        exact: (inner_bilinear hC).1 (v s y) b (v s z) (v s w).
      rewrite /H he' big_split /= -mulr_sumr; ring.
    + move=> y b z w.
      change (H y (b *: z + w) = b * H y z + H y w).
      have he' :
          (\sum_(s : I) C (v s y) (v s (b *: z + w))) =
          \sum_(s : I) (b * C (v s y) (v s z) + C (v s y) (v s w)).
        apply: eq_bigr=> s _; rewrite hL.
        exact: (inner_bilinear hC).2 (v s y) b (v s z) (v s w).
      rewrite /H he' big_split /= -mulr_sumr; ring.
  - move=>z w; rewrite /H; congr (_ * _).
    by apply: eq_bigr=>s _; rewrite (inner_symmetric hC (v s z) (v s w)).
  - by move=> z; rewrite lt_def (hPos z) andbT hEq0.
have hValue z : inner_norm hH z = sobolev_hilbert_differential_length hC e ev z.
  have hDiag : H z z = a * \sum_(s : I) (inner_norm hC (v s z))^+2.
    rewrite /H; congr (_ * _).
    by apply: eq_bigr=>s _; rewrite inner_norm_sqr.
  change (inner_norm hH z = Num.sqrt (a * \sum_(s : I) (inner_norm hC (v s z))^+2)).
  rewrite -hDiag; apply: inner_norm_value; first exact: sqrtr_ge0.
  by rewrite sqr_sqrtr ?hPos.
exists H, hH; split; first exact hValue.
pose M : R := a * #|I|%:R.
have hM : 0 <= M by apply: mulr_ge0; [exact: ltW ha|exact: ler0n].
exists (Num.sqrt M); split; first exact: sqrtr_ge0.
move=>z; rewrite hom_identityE hValue.
have hz : 0 <= NZ z := real_seminorm_nonnegative (continuous_multilinear_norm_is_norm
  (inner_norm_real_norm hC) hZ).1 z.
have hPoint s : inner_norm hC (v s z) <= NZ z.
  have hb := multilinear_operator_bound (continuous_multilinear_norm_laws hZ z) (E s).
  have hProd : (\prod_(i<q) inner_norm hB (E s i)) = 1.
    apply: big1=>i _; rewrite /E ffunE.
    exact: (orthonormal_norm1 hB hOrth (s i)).
  by rewrite -/v hProd mulr1 in hb.
have hSquare : (\sum_(s : I) (inner_norm hC (v s z))^+2) <=
    #|I|%:R * (NZ z)^+2.
  rewrite [leRHS]mulr_natl -sumr_const.
  apply: ler_sum=>s _.
  exact: (lerXn2r 2%N (inner_norm_nonnegative hC _) hz (hPoint s)).
have hBound := ler_wsqrtr (ler_wpM2l (ltW ha) hSquare).
rewrite mulrA -/M (@sqrtrM R _ _ hM) sqrtr_sqr (ger0_norm hz) in hBound.
exact hBound.
Qed.
