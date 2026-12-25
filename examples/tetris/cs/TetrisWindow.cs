using Avalonia;
using Avalonia.Controls;
using Avalonia.Controls.Shapes;
using Avalonia.Input;
using Avalonia.Media;
using Quod.Generated;

/// <summary>Tetris in an Avalonia window. It decides nothing: it draws View, and passes the keys to StepOf.</summary>
public sealed class TetrisWindow : Window
{
    private const int Cell = 30;

    /// <summary>0 nothing, 1..7 the pieces (the colours of Pseudo.NET), 8..14 where the piece would land.</summary>
    public static readonly IBrush[] Colours = new[]
    {
        "#14161c", "#22d3ee", "#facc15", "#a855f7", "#22c55e", "#ef4444", "#3b82f6", "#f97316",
        "#1a3a42", "#403a1c", "#33234a", "#1a3a28", "#421f22", "#1d2c4a", "#422a1a",
    }.Select(c => (IBrush)Brush.Parse(c)).ToArray();

    private readonly Action<Tetris.Sound> play;
    private readonly Canvas canvas = new() { Width = 10 * Cell + 170, Height = 20 * Cell };

    public Tetris.Game Game { get; private set; }
    public Rectangle[][] Cells { get; }
    public Rectangle[] Next { get; }
    public TextBlock Score { get; }
    public TextBlock Over { get; }
    public TextBlock Hint { get; }

    public TetrisWindow(long seed, Action<Tetris.Sound> play)
    {
        this.play = play;
        Game = Tetris.Begin(seed);
        Title = "Tetris, proved in Quod (C#, Avalonia)";
        Background = Brush.Parse("#0b0c10");
        SizeToContent = SizeToContent.WidthAndHeight;
        CanResize = false;
        WindowStartupLocation = WindowStartupLocation.CenterScreen;
        canvas.Margin = new(12);
        Content = canvas;

        Cells = Enumerable.Range(0, 20).Select(y => Enumerable.Range(0, 10).Select(x => Square(x * Cell, y * Cell, Cell)).ToArray()).ToArray();
        const int side = 10 * Cell + 24;
        Write(side, 14, 16, "#9ca3af").Text = "Score";
        Score = Write(side, 34, 28, "#ffffff");
        Write(side, 96, 16, "#9ca3af").Text = "Next";
        Next = Enumerable.Range(0, 4).Select(_ => Square(0, 0, 24)).ToArray();
        Write(side, 240, 14, "#9ca3af").Text = "← →  move\n↑  turn\n↓  down\nspace  drop\nP  pause\nR  restart";
        Over = Write(0, 8 * Cell, 32, "#ffffff");
        Hint = Write(0, 10 * Cell, 16, "#d1d5db");
        foreach (var t in new[] { Over, Hint }) { t.Width = 10 * Cell; t.TextAlignment = TextAlignment.Center; }
        Refresh();
    }

    public void On(Tetris.Event e)
    {
        var step = Tetris.StepOf(Game, e);
        Game = step.Game;
        Refresh();
        play(step.Sound);
    }

    protected override void OnKeyDown(KeyEventArgs e)
    {
        Tetris.Event? what = e.Key switch
        {
            Key.Left => new Tetris.Event.Left(),
            Key.Right => new Tetris.Event.Right(),
            Key.Up => new Tetris.Event.Turn(),
            Key.Down => new Tetris.Event.Down(),
            Key.Space => new Tetris.Event.Drop(),
            Key.P => new Tetris.Event.Pause(),
            Key.R => new Tetris.Event.Restart(),
            _ => null,
        };
        if (what is null) { base.OnKeyDown(e); return; }
        e.Handled = true;
        On(what);
    }

    private void Refresh()
    {
        var s = Tetris.View(Game);
        for (var y = 0; y < 20; y++)
            for (var x = 0; x < 10; x++)
                Cells[y][x].Fill = Colours[s.Rows[y][x]];
        var at = new[] { s.Next.A, s.Next.B, s.Next.C, s.Next.D };
        for (var k = 0; k < 4; k++)
        {
            Canvas.SetLeft(Next[k], 10 * Cell + 25 + at[k].X * 24);
            Canvas.SetTop(Next[k], 127 + at[k].Y * 24);
            Next[k].Fill = Colours[s.NextColour];
        }
        Score.Text = s.Score;
        Over.Text = s.Title;
        Hint.Text = s.Hint;
    }

    private Rectangle Square(double x, double y, double size)
    {
        var r = new Rectangle { Width = size - 2, Height = size - 2, RadiusX = 3, RadiusY = 3 };
        Canvas.SetLeft(r, x + 1);
        Canvas.SetTop(r, y + 1);
        canvas.Children.Add(r);
        return r;
    }

    private TextBlock Write(double x, double y, double size, string colour)
    {
        var t = new TextBlock { FontSize = size, Foreground = Brush.Parse(colour) };
        Canvas.SetLeft(t, x);
        Canvas.SetTop(t, y);
        canvas.Children.Add(t);
        return t;
    }
}
