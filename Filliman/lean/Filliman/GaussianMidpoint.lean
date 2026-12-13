module

public import Filliman.GaussianCertificate

public section

namespace Filliman

namespace GaussianMidpoint

/-- The 40-digit fixed-point denominator from Appendix A. -/
def scale : ℤ := 10 ^ 40

/-- The lower approximation to the Gaussian normalization times `scale`. -/
def normalizer : ℤ := 125331413731550025120788 * 10 ^ 17

def mesh : ℤ := 4096

def nodeDenom : ℤ := 2 * mesh

def denominator : ℤ := mesh * nodeDenom ^ 2 * scale ^ 3

private structure TaylorSum where
  term : ℤ
  expNumerator : ℤ
  integralNumerator : ℤ

/-- Fixed-point estimates for the exponential and the Gaussian tail at
the midpoint `x = a / nodeDenom`. All divisions have the same floor
convention as the integer verifier in the paper. -/
def nodeNumerators (a : ℤ) : ℤ × ℤ :=
  let total := (List.range 90).foldl (init := (⟨scale, scale, scale⟩ : TaylorSum)) fun acc j =>
    let order : ℤ := (j : ℤ) + 1
    let term := (-(a ^ 2) * acc.term) / (2 * nodeDenom ^ 2 * order)
    ⟨term, acc.expNumerator + term, acc.integralNumerator + term / (2 * order + 1)⟩
  (total.expNumerator, normalizer - a * total.integralNumerator / nodeDenom)

/-- Integer numerators for the four moments at a single power. -/
structure Row where
  a : ℤ
  b : ℤ
  v : ℤ
  w : ℤ
  deriving DecidableEq, Repr

private def Row.zero : Row := ⟨0, 0, 0, 0⟩

private def accumulateRows (u p a power : ℤ) : List Row → List Row
  | [] => []
  | row :: tail =>
    let nextPower := power * u / scale
    let weighted := p * nextPower
    let next := {
      a := row.a + weighted * nodeDenom ^ 2 * scale
      b := row.b + weighted * nextPower * nodeDenom ^ 2
      v := row.v + weighted * a * nodeDenom * scale
      w := row.w + weighted * (a ^ 2 - nodeDenom ^ 2) * scale
    }
    next :: accumulateRows u p a nextPower tail

structure Table where
  positiveNodes : Bool
  rows : List Row
  deriving DecidableEq, Repr

def nodeIndexNumerator (index : ℕ) : ℤ := 1 - 6 * nodeDenom + 2 * (index : ℤ)

private def nodePositive (index : ℕ) : Bool :=
  let (f, g) := nodeNumerators (nodeIndexNumerator index)
  decide (0 < f ∧ 0 < g)

private def addNode (table : Table) (index : ℕ) : Table :=
  let a := nodeIndexNumerator index
  let (f, g) := nodeNumerators a
  let u := scale * (4 * f - g) / (4 * f + g)
  let p := scale * f / (2 * normalizer)
  ⟨table.positiveNodes && decide (0 < f ∧ 0 < g), accumulateRows u p a scale table.rows⟩

def nodeCount : ℕ := (12 * mesh).toNat

private def prefixTotals (n : ℕ) : Table :=
  (List.range n).foldl (init := ⟨true, List.replicate 6 Row.zero⟩) addNode

/-- The six rows of fixed-point midpoint sums with common denominator
`denominator`. There are 49,152 midpoints on `[-6,6]`. -/
def totals : Table := prefixTotals nodeCount

/-- The row for moment index `i.val + 1`. -/
def numeratorRow (i : Fin 6) : Row := totals.rows[i.val]?.getD Row.zero

def closeTo (sum center : ℤ) : Prop :=
  |1000000 * sum - center * denominator| < denominator

def rowMatches (row : Row) (i : Fin 6) : Prop :=
  closeTo row.a (centerA i) ∧ closeTo row.b (centerB i) ∧
    closeTo row.v (centerV i) ∧ closeTo row.w (centerW i)

-- The common-denominator sums can also be produced by the Python verifier.
-- This one closed evaluation uses Lean's compiled decision procedure.
private theorem evaluated_totals : totals =
    ⟨true, [
      ⟨
        112_154_915_109_997_464_349_413_857_613_441_082_454_145_451_717_772_323_465_267_093_099_133_023_054_700_506_806_757_621_760_000_000_000_000_000_000_000_000_000_000_000_000_000,
        82_508_768_473_839_868_008_283_045_744_704_157_845_796_929_767_360_751_020_266_361_903_165_397_359_181_858_814_369_527_841_564_571_577_715_635_988_540_132_135_202_319_237_120,
        93_069_117_839_511_989_312_146_020_785_619_706_777_223_985_370_390_449_583_772_634_282_958_613_583_909_037_877_988_229_120_000_000_000_000_000_000_000_000_000_000_000_000_000,
        -50_790_157_505_940_685_848_592_959_327_345_001_675_053_495_007_238_465_903_040_273_352_915_779_708_750_325_387_234_840_280_000_000_000_000_000_000_000_000_000_000_000_000_000⟩,
      ⟨
        82_508_768_473_839_868_008_283_045_744_704_157_845_783_166_232_700_702_223_469_249_394_536_433_206_233_850_705_786_961_920_000_000_000_000_000_000_000_000_000_000_000_000_000,
        36_231_191_968_654_968_109_728_261_334_939_270_045_333_035_559_404_593_443_448_593_486_724_703_390_292_625_736_122_166_290_785_801_633_093_178_522_649_591_183_907_965_894_656,
        40_714_115_825_052_198_948_967_030_243_502_955_697_902_426_316_225_311_797_209_277_399_157_625_701_395_647_014_619_545_600_000_000_000_000_000_000_000_000_000_000_000_000_000,
        34_075_713_434_698_108_487_974_093_052_177_872_409_985_085_172_144_211_858_129_855_634_290_377_337_725_500_758_769_247_040_000_000_000_000_000_000_000_000_000_000_000_000_000⟩,
      ⟨
        44_217_168_421_413_115_174_854_853_424_170_765_596_658_613_022_889_989_700_982_924_115_777_158_414_702_044_639_007_866_880_000_000_000_000_000_000_000_000_000_000_000_000_000,
        18_257_901_423_017_271_808_869_608_957_625_415_203_918_521_555_665_193_693_303_355_629_871_407_585_959_722_110_989_469_847_073_597_583_342_700_499_150_387_222_665_221_898_240,
        53_435_828_294_346_702_005_828_671_825_256_562_569_485_236_896_281_437_042_224_856_058_818_554_481_683_763_471_984_312_320_000_000_000_000_000_000_000_000_000_000_000_000_000,
        -5_759_973_289_810_516_046_687_264_401_358_421_203_799_432_087_978_014_143_204_643_761_172_968_524_662_865_640_192_326_390_000_000_000_000_000_000_000_000_000_000_000_000_000⟩,
      ⟨
        36_231_191_968_654_968_109_728_261_334_939_270_045_317_888_107_869_783_678_747_871_394_829_499_740_272_726_378_712_924_160_000_000_000_000_000_000_000_000_000_000_000_000_000,
        10_033_401_746_244_010_964_180_411_607_598_067_241_187_883_831_660_801_689_651_642_089_542_161_445_716_913_385_877_334_782_875_366_821_969_556_843_335_215_892_764_930_605_056,
        24_544_429_019_313_446_687_200_634_711_336_727_320_336_653_779_144_590_675_152_493_524_132_782_789_917_809_272_242_749_440_000_000_000_000_000_000_000_000_000_000_000_000_000,
        33_480_755_943_568_930_971_178_679_798_700_969_862_824_035_550_851_998_012_006_550_539_815_687_819_894_687_699_252_233_570_000_000_000_000_000_000_000_000_000_000_000_000_000⟩,
      ⟨
        20_085_868_056_738_313_941_164_716_472_624_561_768_247_034_813_901_682_110_811_602_694_045_051_850_726_730_650_510_950_400_000_000_000_000_000_000_000_000_000_000_000_000_000,
        5_897_508_889_418_264_762_863_493_711_492_582_113_966_830_611_535_623_693_594_629_928_320_620_016_406_854_676_947_870_293_633_040_905_510_442_211_570_540_602_958_391_803_904,
        31_516_687_468_471_023_310_111_913_128_649_065_060_925_956_157_578_356_350_520_729_642_327_193_306_853_244_219_163_934_720_000_000_000_000_000_000_000_000_000_000_000_000_000,
        1_601_370_227_038_218_704_765_677_196_525_170_846_609_192_783_698_171_529_964_165_315_504_010_672_685_475_082_307_942_880_000_000_000_000_000_000_000_000_000_000_000_000_000⟩,
      ⟨
        18_257_901_423_017_271_808_869_608_957_625_415_203_899_014_368_021_816_963_197_504_120_359_266_397_121_392_820_239_728_640_000_000_000_000_000_000_000_000_000_000_000_000_000,
        3_676_275_345_078_035_437_823_853_723_756_215_082_554_552_419_423_285_356_844_664_215_803_142_561_436_487_303_678_415_038_260_632_743_204_230_671_943_605_602_781_717_594_112,
        13_485_897_743_519_038_362_014_423_442_609_401_635_199_227_311_015_282_292_365_263_281_778_792_544_911_784_472_842_485_760_000_000_000_000_000_000_000_000_000_000_000_000_000,
        26_828_667_817_102_705_139_675_813_965_785_195_998_294_377_241_684_251_686_552_938_487_645_638_878_330_012_377_416_790_490_000_000_000_000_000_000_000_000_000_000_000_000_000⟩]⟩ := by native_decide

private theorem foldPositiveNodes (indices : List ℕ) (table : Table) :
    (indices.foldl addNode table).positiveNodes = (table.positiveNodes && indices.all nodePositive) := by
  induction indices generalizing table with
  | nil => simp
  | cons index tail ih =>
    rw [List.foldl_cons, ih]
    change ((table.positiveNodes && nodePositive index) && tail.all nodePositive) =
      (table.positiveNodes && (nodePositive index && tail.all nodePositive))
    exact Bool.and_assoc ..

private theorem totals_positive_eq :
    totals.positiveNodes = (List.range nodeCount).all nodePositive := by
  simp only [totals, prefixTotals, foldPositiveNodes, Bool.true_and]

/-- The two fixed-point approximations are positive at each midpoint,
so all subsequent ratios use positive denominators. -/
theorem positive_at_node (index : ℕ) (hindex : index < nodeCount) :
    0 < (nodeNumerators (nodeIndexNumerator index)).1 ∧
      0 < (nodeNumerators (nodeIndexNumerator index)).2 := by
  have h : totals.positiveNodes = true := congrArg Table.positiveNodes evaluated_totals
  rw [totals_positive_eq, List.all_eq_true] at h
  exact of_decide_eq_true (h index (List.mem_range.mpr hindex))

/-- Each of the 24 integer midpoint sums is within one millionth of
the corresponding center after division by the common denominator. -/
theorem exact_midpoint_sums (i : Fin 6) : rowMatches (numeratorRow i) i := by
  fin_cases i <;> norm_num [rowMatches, numeratorRow, evaluated_totals, closeTo, centerA,
    centerB, centerV, centerW, denominator, mesh, nodeDenom, scale, Matrix.cons_val_zero, Matrix.cons_val_succ]

private theorem real_closeTo {sum center : ℤ} (h : closeTo sum center) :
    |(sum : ℝ) / (denominator : ℝ) - (center : ℝ) / 1000000| < 1 / 1000000 := by
  have hi : 0 < denominator := by norm_num [denominator, mesh, nodeDenom, scale]
  have hd : (0 : ℝ) < (denominator : ℝ) := by exact_mod_cast hi
  have ha : |(1000000 : ℝ) * (sum : ℝ) - (center : ℝ) * (denominator : ℝ)| <
      (denominator : ℝ) := by
    unfold closeTo at h
    exact_mod_cast h
  calc
    _ = |(1000000 : ℝ) * (sum : ℝ) - (center : ℝ) * (denominator : ℝ)| /
        (1000000 * (denominator : ℝ)) := by
      rw [← abs_of_pos (show (0 : ℝ) < 1000000 * (denominator : ℝ) by positivity), ← abs_div]
      congr 1
      field_simp
    _ < (denominator : ℝ) / (1000000 * (denominator : ℝ)) :=
      div_lt_div_of_pos_right ha (by positivity)
    _ = _ := by field_simp

theorem midpoint_center_enclosures (i : Fin 6) :
    let row := numeratorRow i
    |(row.a : ℝ) / (denominator : ℝ) - (centerA i : ℝ) / 1000000| < 1 / 1000000 ∧
    |(row.b : ℝ) / (denominator : ℝ) - (centerB i : ℝ) / 1000000| < 1 / 1000000 ∧
    |(row.v : ℝ) / (denominator : ℝ) - (centerV i : ℝ) / 1000000| < 1 / 1000000 ∧
    |(row.w : ℝ) / (denominator : ℝ) - (centerW i : ℝ) / 1000000| < 1 / 1000000 := by
  obtain ⟨ha, hb, hv, hw⟩ := exact_midpoint_sums i
  exact ⟨real_closeTo ha, real_closeTo hb, real_closeTo hv, real_closeTo hw⟩

end GaussianMidpoint

end Filliman
